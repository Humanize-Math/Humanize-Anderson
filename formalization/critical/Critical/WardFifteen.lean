import Critical.WardLegs

/-! The two internal pairs, or any two of the three crossed
pairs, determine the four frequencies. This counts fifteen
terms even when all labels coincide. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance WardFifteenFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance WardFifteenProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 310000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
open Ward

namespace Wick

local notation "Y" => (I × I) × (I × I)

theorem sixth_cost (hs : Summable (covariance φ i.ε)) (s : Finset Y) :
    Cost s (fun v => wick6 φ W i (a v) (b v) (c v) (d v) (e v) (f v))
      (15*(∑' k, covariance φ i.ε k)^2) := by
  have h0 := pair_cost φ W i hs s a b e f c d (fun _ _ ha hb he hf =>
    Prod.ext (ab ha hb) (ef he hf))
  have h1 := pair_cost φ W i hs s a b d f c e (fun _ _ ha hb hd hf =>
    Prod.ext (ab ha hb) (df hd hf))
  have h2 := pair_cost φ W i hs s a b d e c f (fun _ _ ha hb hd he =>
    Prod.ext (ab ha hb) (de hd he))
  have h3 := pair_cost φ W i hs s a c e f b d (fun _ _ ha hc he hf =>
    Prod.ext (ac ha hc) (ef he hf))
  have h4 := pair_cost φ W i hs s a c d f b e (fun _ _ ha hc hd hf =>
    Prod.ext (ac ha hc) (df hd hf))
  have h5 := pair_cost φ W i hs s a c d e b f (fun _ _ ha hc hd he =>
    Prod.ext (ac ha hc) (de hd he))
  have h6 := pair_cost φ W i hs s b c e f a d (fun _ _ hb hc he hf =>
    Prod.ext (bc hb hc) (ef he hf))
  have h7 := pair_cost φ W i hs s a d b e c f (fun _ _ ha hd hb he =>
    Prod.ext (ab ha hb) (de hd he))
  have h8 := pair_cost φ W i hs s a d b f c e (fun _ _ ha hd hb hf =>
    Prod.ext (ab ha hb) (df hd hf))
  have h9 := pair_cost φ W i hs s b c d f a e (fun _ _ hb hc hd hf =>
    Prod.ext (bc hb hc) (df hd hf))
  have h10 := pair_cost φ W i hs s a e b d c f (fun _ _ ha he hb hd =>
    Prod.ext (ab ha hb) (de hd he))
  have h11 := pair_cost φ W i hs s a e b f c d (fun _ _ ha he hb hf =>
    Prod.ext (ab ha hb) (ef he hf))
  have h12 := pair_cost φ W i hs s b c d e a f (fun _ _ hb hc hd he =>
    Prod.ext (bc hb hc) (de hd he))
  have h13 := pair_cost φ W i hs s a f b d c e (fun _ _ ha hf hb hd =>
    Prod.ext (ab ha hb) (df hd hf))
  have h14 := pair_cost φ W i hs s a f b e c d (fun _ _ ha hf hb he =>
    Prod.ext (ab ha hb) (ef he hf))
  have he : (fun v => wick6 φ W i (a v) (b v) (c v) (d v) (e v) (f v)) =
      (fun v =>
        rawCov φ W i (a v) (b v)*rawCov φ W i (e v) (f v)*rawCov φ W i (c v) (d v) +
        rawCov φ W i (a v) (b v)*rawCov φ W i (d v) (f v)*rawCov φ W i (c v) (e v) +
        rawCov φ W i (a v) (b v)*rawCov φ W i (d v) (e v)*rawCov φ W i (c v) (f v) +
        rawCov φ W i (a v) (c v)*rawCov φ W i (e v) (f v)*rawCov φ W i (b v) (d v) +
        rawCov φ W i (a v) (c v)*rawCov φ W i (d v) (f v)*rawCov φ W i (b v) (e v) +
        rawCov φ W i (a v) (c v)*rawCov φ W i (d v) (e v)*rawCov φ W i (b v) (f v) +
        rawCov φ W i (b v) (c v)*rawCov φ W i (e v) (f v)*rawCov φ W i (a v) (d v) +
        rawCov φ W i (a v) (d v)*rawCov φ W i (b v) (e v)*rawCov φ W i (c v) (f v) +
        rawCov φ W i (a v) (d v)*rawCov φ W i (b v) (f v)*rawCov φ W i (c v) (e v) +
        rawCov φ W i (b v) (c v)*rawCov φ W i (d v) (f v)*rawCov φ W i (a v) (e v) +
        rawCov φ W i (a v) (e v)*rawCov φ W i (b v) (d v)*rawCov φ W i (c v) (f v) +
        rawCov φ W i (a v) (e v)*rawCov φ W i (b v) (f v)*rawCov φ W i (c v) (d v) +
        rawCov φ W i (b v) (c v)*rawCov φ W i (d v) (e v)*rawCov φ W i (a v) (f v) +
        rawCov φ W i (a v) (f v)*rawCov φ W i (b v) (d v)*rawCov φ W i (c v) (e v) +
        rawCov φ W i (a v) (f v)*rawCov φ W i (b v) (e v)*rawCov φ W i (c v) (d v)) := by
    funext v
    unfold wick6 wick4
    ring
  rw [he]
  have hh := ((((((((((((((h0.plus h1).plus h2).plus h3).plus h4).plus h5).plus h6).plus h7).plus h8).plus h9).plus h10).plus h11).plus h12).plus h13).plus h14)
  unfold Cost at hh ⊢
  exact hh.trans_eq (by ring)

end Wick
end Critical.Trajectory.FirstContact.Outer
