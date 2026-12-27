import Contract43

/-! Types and trusted axioms of every named project declaration. -/

set_option pp.fullNames true
set_option format.width 96
namespace Isolation43
open SimpleGraph
/-- The joint claim for direct external type checking. -/
def Canonical : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    IsLeast {n : ℕ | k + 2 < n ∧ ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = n ∧
      (G.Connected ∧ ∀ x : V, (G.induce {y | y ≠ x}).Connected) ∧
      3 ≤ Literal.number G k} (min (3 * k) (2 * k + 4)) ∧
    IsLeast {n : ℕ | k + 2 < n ∧ ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = n ∧
      (G.Connected ∧ ∀ ⦃x y⦄, G.Adj x y → (G.deleteEdges {s(x,y)}).Connected) ∧
      3 ≤ Literal.number G k} (min (3 * k) (2 * k + 4))

example : Canonical := Literal.pair
end Isolation43

#check @Isolation43.Canonical
#print axioms Isolation43.Canonical

#check @Isolation43.Literal.closed
#print axioms Isolation43.Literal.closed
#check @Isolation43.Literal.admissible
#print axioms Isolation43.Literal.admissible
#check @Isolation43.Literal.number
#print axioms Isolation43.Literal.number
#check @Isolation43.Literal.in_closed
#print axioms Isolation43.Literal.in_closed
#check @Isolation43.Literal.no_isolates
#print axioms Isolation43.Literal.no_isolates
#check @Isolation43.Literal.residual
#print axioms Isolation43.Literal.residual
#check @Isolation43.Literal.admissible_iff
#print axioms Isolation43.Literal.admissible_iff
#check @Isolation43.Literal.number_eq
#print axioms Isolation43.Literal.number_eq
#check @Isolation43.Literal.min_exists
#print axioms Isolation43.Literal.min_exists
#check @Isolation43.Literal.pair
#print axioms Isolation43.Literal.pair
#check @Isolation43.Apart
#print axioms Isolation43.Apart
#check @Isolation43.Out
#print axioms Isolation43.Out
#check @Isolation43.Apart.symm
#print axioms Isolation43.Apart.symm
#check @Isolation43.misses_clique
#print axioms Isolation43.misses_clique
#check @Isolation43.witness_pair
#print axioms Isolation43.witness_pair
#check @Isolation43.three_cliques
#print axioms Isolation43.three_cliques
#check @Isolation43.remote_apart
#print axioms Isolation43.remote_apart
#check @Isolation43.cover_three
#print axioms Isolation43.cover_three
#check @Isolation43.replacement_disjoint
#print axioms Isolation43.replacement_disjoint
#check @Isolation43.one_side
#print axioms Isolation43.one_side
#check @Isolation43.Cross
#print axioms Isolation43.Cross
#check @Isolation43.TwoCuts
#print axioms Isolation43.TwoCuts
#check @Isolation43.reachable_closed
#print axioms Isolation43.reachable_closed
#check @Isolation43.exists_cross
#print axioms Isolation43.exists_cross
#check @Isolation43.EdgeOK.twoCuts
#print axioms Isolation43.EdgeOK.twoCuts
#check @Isolation43.third_vertex
#print axioms Isolation43.third_vertex
#check @Isolation43.reach_without_edge
#print axioms Isolation43.reach_without_edge
#check @Isolation43.VertexOK.edgeOK
#print axioms Isolation43.VertexOK.edgeOK
#check @Isolation43.vertexOK_of_deletions
#print axioms Isolation43.vertexOK_of_deletions
#check @Isolation43.TwoCuts.no_unique
#print axioms Isolation43.TwoCuts.no_unique
#check @Isolation43.Near
#print axioms Isolation43.Near
#check @Isolation43.Total
#print axioms Isolation43.Total
#check @Isolation43.iota
#print axioms Isolation43.iota
#check @Isolation43.Remote
#print axioms Isolation43.Remote
#check @Isolation43.VertexOK
#print axioms Isolation43.VertexOK
#check @Isolation43.EdgeOK
#print axioms Isolation43.EdgeOK
#check @Isolation43.Orders
#print axioms Isolation43.Orders
#check @Isolation43.bound
#print axioms Isolation43.bound
#check @Isolation43.Target
#print axioms Isolation43.Target
#check @Isolation43.spread
#print axioms Isolation43.spread
#check @Isolation43.Frame
#print axioms Isolation43.Frame
#check @Isolation43.Frame.avoid
#print axioms Isolation43.Frame.avoid
#check @Isolation43.Frame.contact
#print axioms Isolation43.Frame.contact
#check @Isolation43.Frame.deleted
#print axioms Isolation43.Frame.deleted
#check @Isolation43.Frame.vertexOK
#print axioms Isolation43.Frame.vertexOK
#check @Isolation43.Attains
#print axioms Isolation43.Attains
#check @Isolation43.nine_attains
#print axioms Isolation43.nine_attains
#check @Isolation43.overlap_attains
#print axioms Isolation43.overlap_attains
#check @Isolation43.sharp
#print axioms Isolation43.sharp
#check @Isolation43.legal
#print axioms Isolation43.legal
#check @Isolation43.membership
#print axioms Isolation43.membership
#check @Isolation43.least_vertex
#print axioms Isolation43.least_vertex
#check @Isolation43.least_edge
#print axioms Isolation43.least_edge
#check @Isolation43.first_orders
#print axioms Isolation43.first_orders
#check @Isolation43.result
#print axioms Isolation43.result
#check @Isolation43.lone_crossing
#print axioms Isolation43.lone_crossing
#check @Isolation43.no_shared_exit
#print axioms Isolation43.no_shared_exit
#check @Isolation43.Exit
#print axioms Isolation43.Exit
#check @Isolation43.Solo
#print axioms Isolation43.Solo
#check @Isolation43.has_exit
#print axioms Isolation43.has_exit
#check @Isolation43.solo_or_solo
#print axioms Isolation43.solo_or_solo
#check @Isolation43.solo_crossing
#print axioms Isolation43.solo_crossing
#check @Isolation43.misses_smaller
#print axioms Isolation43.misses_smaller
#check @Isolation43.no_middle
#print axioms Isolation43.no_middle
#check @Isolation43.no_solo
#print axioms Isolation43.no_solo
#check @Isolation43.pair_lower
#print axioms Isolation43.pair_lower
#check @Isolation43.edge_lower
#print axioms Isolation43.edge_lower
#check @Isolation43.vertex_lower
#print axioms Isolation43.vertex_lower
#check @Isolation43.Nine.group
#print axioms Isolation43.Nine.group
#check @Isolation43.Nine.joined
#print axioms Isolation43.Nine.joined
#check @Isolation43.Nine.graph
#print axioms Isolation43.Nine.graph
#check @Isolation43.Nine.decAdj
#print axioms Isolation43.Nine.decAdj
#check @Isolation43.Nine.decNear
#print axioms Isolation43.Nine.decNear
#check @Isolation43.Nine.anchor
#print axioms Isolation43.Nine.anchor
#check @Isolation43.Nine.frame
#print axioms Isolation43.Nine.frame
#check @Isolation43.Nine.vertex
#print axioms Isolation43.Nine.vertex
#check @Isolation43.Nine.witness
#print axioms Isolation43.Nine.witness
#check @Isolation43.Nine.table
#print axioms Isolation43.Nine.table
#check @Isolation43.Nine.remote
#print axioms Isolation43.Nine.remote
#check @Isolation43.Nine.three
#print axioms Isolation43.Nine.three
#check @Isolation43.Nine.edge
#print axioms Isolation43.Nine.edge
#check @Isolation43.Overlap.Index
#print axioms Isolation43.Overlap.Index
#check @Isolation43.Overlap.Point
#print axioms Isolation43.Overlap.Point
#check @Isolation43.Overlap.joined
#print axioms Isolation43.Overlap.joined
#check @Isolation43.Overlap.symmetry
#print axioms Isolation43.Overlap.symmetry
#check @Isolation43.Overlap.no_loop
#print axioms Isolation43.Overlap.no_loop
#check @Isolation43.Overlap.graph
#print axioms Isolation43.Overlap.graph
#check @Isolation43.Overlap.order
#print axioms Isolation43.Overlap.order
#check @Isolation43.Overlap.point
#print axioms Isolation43.Overlap.point
#check @Isolation43.Overlap.point_inj
#print axioms Isolation43.Overlap.point_inj
#check @Isolation43.Overlap.port
#print axioms Isolation43.Overlap.port
#check @Isolation43.Overlap.anchor
#print axioms Isolation43.Overlap.anchor
#check @Isolation43.Overlap.anchor_injective
#print axioms Isolation43.Overlap.anchor_injective
#check @Isolation43.Overlap.anchor_step
#print axioms Isolation43.Overlap.anchor_step
#check @Isolation43.Overlap.port_near
#print axioms Isolation43.Overlap.port_near
#check @Isolation43.Overlap.contacts
#print axioms Isolation43.Overlap.contacts
#check @Isolation43.Overlap.frame
#print axioms Isolation43.Overlap.frame
#check @Isolation43.Overlap.vertex
#print axioms Isolation43.Overlap.vertex
#check @Isolation43.Overlap.edge
#print axioms Isolation43.Overlap.edge
#check @Isolation43.Overlap.witness
#print axioms Isolation43.Overlap.witness
#check @Isolation43.Overlap.witness_mem
#print axioms Isolation43.Overlap.witness_mem
#check @Isolation43.Overlap.witness_card
#print axioms Isolation43.Overlap.witness_card
#check @Isolation43.Overlap.witness_clique
#print axioms Isolation43.Overlap.witness_clique
#check @Isolation43.Overlap.other_far
#print axioms Isolation43.Overlap.other_far
#check @Isolation43.Overlap.connector_far
#print axioms Isolation43.Overlap.connector_far
#check @Isolation43.Overlap.every_edge
#print axioms Isolation43.Overlap.every_edge
#check @Isolation43.Overlap.remote
#print axioms Isolation43.Overlap.remote
#check @Isolation43.Overlap.three
#print axioms Isolation43.Overlap.three
#check @Isolation43.iota_le
#print axioms Isolation43.iota_le
#check @Isolation43.iota_attained
#print axioms Isolation43.iota_attained
#check @Isolation43.empty_iff
#print axioms Isolation43.empty_iff
#check @Isolation43.singleton_fails
#print axioms Isolation43.singleton_fails
#check @Isolation43.pair_no_isolates
#print axioms Isolation43.pair_no_isolates
#check @Isolation43.remote_of_three
#print axioms Isolation43.remote_of_three
#check @Isolation43.small_pair
#print axioms Isolation43.small_pair
#check @Isolation43.remote_no_pair
#print axioms Isolation43.remote_no_pair
#check @Isolation43.Remote.has_clique
#print axioms Isolation43.Remote.has_clique
#check @Isolation43.edge_criterion
#print axioms Isolation43.edge_criterion
