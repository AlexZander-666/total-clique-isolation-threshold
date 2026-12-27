import Cuts43

/-! A six-cycle with two contacts per vertex survives deletion of any one vertex. -/

open SimpleGraph
open scoped Classical
namespace Isolation43

variable {V : Type*} {G : SimpleGraph V}

/-- It suffices to propagate from the point after the omitted position around the cycle. -/
theorem spread (P : Fin 6 → Prop) (r : Fin 6)
    (step : ∀ i j : Fin 6, i ≠ r → j ≠ r → i + 1 = j → P i → P j)
    (start : P (r + 1)) (i : Fin 6) (ne : i ≠ r) : P i :=
  have h₂ := step (r+1) (r+2) (by omega) (by omega) (by omega) start
  have h₃ := step (r+2) (r+3) (by omega) (by omega) (by omega) h₂
  have h₄ := step (r+3) (r+4) (by omega) (by omega) (by omega) h₃
  have h₅ := step (r+4) (r+5) (by omega) (by omega) (by omega) h₄
  have cases : i = r+1 ∨ i = r+2 ∨ i = r+3 ∨ i = r+4 ∨ i = r+5 := by omega
  by grind

/-- The frame is specified by an injection, consecutive edges, and two closed contacts.
The conditions apply to the frame vertices themselves as well. -/
structure Frame (G : SimpleGraph V) (f : Fin 6 → V) : Prop where
  injective : Function.Injective f
  step : ∀ i, G.Adj (f i) (f (i + 1))
  contacts : ∀ v, ∃ i j, i ≠ j ∧ Near G (f i) v ∧ Near G (f j) v

variable {f : Fin 6 → V}

theorem Frame.avoid (h : Frame G f) (p : V) : ∃ r, ∀ i, i ≠ r → f i ≠ p :=
  if hp : ∃ r, f r = p then
    let ⟨r, hr⟩ := hp
    ⟨r, fun _ ne eq ↦ ne (h.injective (eq.trans hr.symm))⟩
  else ⟨0, fun i _ eq ↦ hp ⟨i, eq⟩⟩

theorem Frame.contact (h : Frame G f) (r : Fin 6) (v : V) :
    ∃ i, i ≠ r ∧ Near G (f i) v :=
  let ⟨i, j, ne, hi, hj⟩ := h.contacts v
  if e : i = r then ⟨j, fun ej ↦ ne (e.trans ej.symm), hj⟩ else ⟨i, e, hi⟩

theorem Frame.deleted (h : Frame G f) (p : V) :
    (G.induce {v | v ≠ p}).Connected :=
  let ⟨r, live⟩ := h.avoid p
  let H := G.induce {v | v ≠ p}
  let root : {v : V | v ≠ p} := ⟨f (r + 1), live _ (by omega)⟩
  let P := fun i ↦ ∀ hi : f i ≠ p, H.Reachable root ⟨f i, hi⟩
  have step : ∀ i j : Fin 6, i ≠ r → j ≠ r → i + 1 = j → P i → P j :=
    fun i j ir _ e hi hj ↦
      have adj : G.Adj (f i) (f j) := e ▸ h.step i
      (hi (live i ir)).trans
        (show H.Adj ⟨f i, live i ir⟩ ⟨f j, hj⟩ from adj).reachable
  have onFrame := spread P r step (fun _ ↦ Reachable.rfl)
  (connected_iff_exists_forall_reachable H).mpr ⟨root, fun v ↦
    let ⟨i, ne, near⟩ := h.contact r v.val
    let u : {w : V | w ≠ p} := ⟨f i, live i ne⟩
    have last : H.Reachable u v := near.elim
      (fun e ↦ (show u = v from Subtype.ext e.symm) ▸ Reachable.refl u)
      (fun adj ↦ (show H.Adj u v from adj).reachable)
    (onFrame i ne (live i ne)).trans last⟩

theorem Frame.vertexOK [Fintype V] (h : Frame G f) (hn : 2 < Fintype.card V) :
    VertexOK G :=
  vertexOK_of_deletions hn h.deleted

end Isolation43
