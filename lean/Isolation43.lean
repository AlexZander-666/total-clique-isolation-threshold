import Lower43
import Nine43
import Overlap43

/-!
# The first order with total k-clique isolation number at least three

Only the threshold at vertex or edge connectivity two is asserted. The two classes
are kept distinct, even though both least orders are attained by the same graph.
-/

open SimpleGraph
namespace Isolation43

/-- One graph realizing both upper bounds. -/
def Attains (k n : ℕ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (G : SimpleGraph U),
    Fintype.card U = n ∧ VertexOK G ∧ EdgeOK G ∧ 3 ≤ iota G k

theorem nine_attains : Attains 3 (bound 3) :=
  ⟨Fin 9, inferInstance, Nine.graph, Fintype.card_fin 9, Nine.vertex, Nine.edge, Nine.three⟩

theorem overlap_attains (m : ℕ) : Attains (m+1) (2 * (m+1) + 4) :=
  ⟨Overlap.Point m, inferInstance, Overlap.graph m, Overlap.order m,
    Overlap.vertex m, Overlap.edge m, Overlap.three m⟩

theorem sharp (k : ℕ) (hk : 3 ≤ k) : Attains k (bound k) :=
  if e : k = 3 then e.symm ▸ nine_attains else
    have eq : bound k = 2 * k + 4 := min_eq_right (by omega)
    have hg : Attains k (2 * k + 4) :=
      (show (k-1)+1 = k by omega) ▸ overlap_attains (k-1)
    eq.symm ▸ hg

theorem legal (k : ℕ) (hk : 3 ≤ k) : k + 2 < bound k :=
  lt_min (by omega) (by omega)

/-- Both upper constructions exist in the original domain. -/
theorem membership (k : ℕ) (hk : 3 ≤ k) :
    bound k ∈ Orders VertexOK k ∧ bound k ∈ Orders EdgeOK k :=
  let ⟨U, inst, G, hn, hv, he, ht⟩ := sharp k hk
  ⟨⟨legal k hk, U, inst, G, hn, hv, ht⟩, ⟨legal k hk, U, inst, G, hn, he, ht⟩⟩

theorem least_vertex (k : ℕ) (hk : 3 ≤ k) : IsLeast (Orders VertexOK k) (bound k) :=
  ⟨(membership k hk).1, fun _ h ↦
    let ⟨_, inst, _, hn, hv, ht⟩ := h.2
    letI := inst
    (vertex_lower hk (h.1.trans_eq hn.symm) hv ht).trans_eq hn⟩

theorem least_edge (k : ℕ) (hk : 3 ≤ k) : IsLeast (Orders EdgeOK k) (bound k) :=
  ⟨(membership k hk).2, fun _ h ↦
    let ⟨_, inst, _, hn, he, ht⟩ := h.2
    letI := inst
    (edge_lower hk (h.1.trans_eq hn.symm) he ht).trans_eq hn⟩

/-- The joint answer in the original domain. The minimum is 9 for k=3 and 2k+4 for k≥4. -/
theorem first_orders (k : ℕ) (hk : 3 ≤ k) :
    IsLeast (Orders VertexOK k) (min (3*k) (2*k+4)) ∧
    IsLeast (Orders EdgeOK k) (min (3*k) (2*k+4)) :=
  ⟨least_vertex k hk, least_edge k hk⟩

theorem result : ∀ k : ℕ, 3 ≤ k → Target k := first_orders

end Isolation43
