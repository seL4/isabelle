/*  Title:      Tools/jEdit/src/pide_docking_framework.scala
    Author:     Makarius

PIDE docking framework: "Original" with some add-ons.
*/

package isabelle.jedit

import scala.language.unsafeNulls

import isabelle._

import java.util.{List => JList}
import java.awt.event.{ActionListener, ActionEvent}
import javax.swing.{JComponent, JPopupMenu, JMenuItem}

import org.gjt.sp.jedit.{EditBus, View}
import org.gjt.sp.jedit.gui.{DockableWindowManagerProvider, DockableWindowFactory,
  DockableWindowManager, DockableWindowManagerImpl, DockableWindowContainer,
  FloatingWindowContainer, PanelWindowContainer}
import org.gjt.sp.jedit.msg.PluginUpdate


class PIDE_Docking_Framework extends DockableWindowManagerProvider {
  override def create(
    view: View,
    instance: DockableWindowFactory,
    config: View.ViewConfig): DockableWindowManager =
  new DockableWindowManagerImpl(view, instance, config) {
    private var dockables = Map.empty[Dockable, Option[String]]

    override def showDockableWindow(name: String): Unit = {
      super.showDockableWindow(name)
      getDockable(name) match {
        case dockable: Dockable => dockables += (dockable -> Some(name))
        case _ =>
      }
      check_disposed()
    }

    override def floatDockableWindow(name: String): JComponent = {
      val window = super.floatDockableWindow(name)
      window match {
        case dockable: Dockable => dockables += (dockable -> None)
        case _ =>
      }
      check_disposed()
      window
    }

    def check_disposed(close: Boolean = false): Unit = {
      def is_used(dockable: Dockable, perhaps_name: Option[String]): Boolean =
        perhaps_name match {
          case Some(name) => getDockable(name) eq dockable
          case None => dockable.isDisplayable
        }

      val (retained, removed) = dockables.partition(!close && is_used(_, _))
      dockables = retained
      Exn.release_first(for ((dockable, _) <- removed.toList) yield Exn.capture(dockable.dispose()))
    }

    override def createPopupMenu(
      container: DockableWindowContainer,
      dockable_name: String,
      clone: Boolean
    ): JPopupMenu = {
      val menu = super.createPopupMenu(container, dockable_name, clone)

      val detach_operation: Option[() => Unit] =
        container match {
          case floating: FloatingWindowContainer =>
            Untyped.get[AnyRef](Untyped.get[AnyRef](floating, "entry"), "win") match {
              case dockable: Dockable => dockable.detach_operation
              case _ => None
            }

          case panel: PanelWindowContainer =>
            val entries = Untyped.get[JList[AnyRef]](panel, "dockables").toArray
            val wins =
              (for {
                entry <- entries.iterator
                if Untyped.get[String](Untyped.get(entry, "factory"), "name") == dockable_name
                win = Untyped.get[Any](entry, "win")
                if win != null
              } yield win).toList
            wins match {
              case List(dockable: Dockable) => dockable.detach_operation
              case _ => None
            }

          case _ => None
        }
      if (detach_operation.isDefined) {
        val detach_item = new JMenuItem("Detach")
        detach_item.addActionListener(new ActionListener {
          def actionPerformed(evt: ActionEvent): Unit = detach_operation.get.apply()
        })
        menu.add(detach_item)
      }

      menu
    }

    @EditBus.EBHandler
    override def handlePluginUpdate(msg: PluginUpdate): Unit = {
      super.handlePluginUpdate(msg)
      check_disposed()
    }

    override def close(): Unit = {
      super.close()
      check_disposed(close = true)
    }
  }
}
