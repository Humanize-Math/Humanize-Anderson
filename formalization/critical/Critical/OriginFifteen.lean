import Critical.OriginPair

/-! Summing the variation of all fifteen Wick contractions. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 290000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {i j : Cutoff}
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

variable {Q : KineticMatrix} {τ g q : ℝ}
open Ward
open Wick


namespace Wick
local notation "Freq" => (Fin 4 → ℤ)
variable {Y : Type*} {s : Finset Y} {h L M D : ℝ} {w : Freq → ℝ}


local notation "Labels" => (Freq × Freq) × (Freq × Freq)

theorem sixth_difference (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (p : Envelope φ i j h M w) (hh : h ≠ 0) (s : Finset Labels) :
    Difference s (fun t v => wick6 φ W t (a v) (b v) (c v) (d v) (e v) (f v))
      i j (15*((2+M)*|h|)*(∑' k, w k)^2) := by
  have h0 := difference_pair W p hh s a b e f c d (fun _ _ ha hb he hf =>
    Prod.ext (ab ha hb) (ef he hf))
  have h1 := difference_pair W p hh s a b d f c e (fun _ _ ha hb hd hf =>
    Prod.ext (ab ha hb) (df hd hf))
  have h2 := difference_pair W p hh s a b d e c f (fun _ _ ha hb hd he =>
    Prod.ext (ab ha hb) (de hd he))
  have h3 := difference_pair W p hh s a c e f b d (fun _ _ ha hc he hf =>
    Prod.ext (ac ha hc) (ef he hf))
  have h4 := difference_pair W p hh s a c d f b e (fun _ _ ha hc hd hf =>
    Prod.ext (ac ha hc) (df hd hf))
  have h5 := difference_pair W p hh s a c d e b f (fun _ _ ha hc hd he =>
    Prod.ext (ac ha hc) (de hd he))
  have h6 := difference_pair W p hh s b c e f a d (fun _ _ hb hc he hf =>
    Prod.ext (bc hb hc) (ef he hf))
  have h7 := difference_pair W p hh s a d b e c f (fun _ _ ha hd hb he =>
    Prod.ext (ab ha hb) (de hd he))
  have h8 := difference_pair W p hh s a d b f c e (fun _ _ ha hd hb hf =>
    Prod.ext (ab ha hb) (df hd hf))
  have h9 := difference_pair W p hh s b c d f a e (fun _ _ hb hc hd hf =>
    Prod.ext (bc hb hc) (df hd hf))
  have h10 := difference_pair W p hh s a e b d c f (fun _ _ ha he hb hd =>
    Prod.ext (ab ha hb) (de hd he))
  have h11 := difference_pair W p hh s a e b f c d (fun _ _ ha he hb hf =>
    Prod.ext (ab ha hb) (ef he hf))
  have h12 := difference_pair W p hh s b c d e a f (fun _ _ hb hc hd he =>
    Prod.ext (bc hb hc) (de hd he))
  have h13 := difference_pair W p hh s a f b d c e (fun _ _ ha hf hb hd =>
    Prod.ext (ab ha hb) (df hd hf))
  have h14 := difference_pair W p hh s a f b e c d (fun _ _ ha hf hb he =>
    Prod.ext (ab ha hb) (ef he hf))
  have he : (fun (t : Cutoff) v => wick6 φ W t (a v) (b v) (c v) (d v) (e v) (f v)) =
      (fun (t : Cutoff) v =>
        rawCov φ W t (a v) (b v)*rawCov φ W t (e v) (f v)*rawCov φ W t (c v) (d v) +
        rawCov φ W t (a v) (b v)*rawCov φ W t (d v) (f v)*rawCov φ W t (c v) (e v) +
        rawCov φ W t (a v) (b v)*rawCov φ W t (d v) (e v)*rawCov φ W t (c v) (f v) +
        rawCov φ W t (a v) (c v)*rawCov φ W t (e v) (f v)*rawCov φ W t (b v) (d v) +
        rawCov φ W t (a v) (c v)*rawCov φ W t (d v) (f v)*rawCov φ W t (b v) (e v) +
        rawCov φ W t (a v) (c v)*rawCov φ W t (d v) (e v)*rawCov φ W t (b v) (f v) +
        rawCov φ W t (b v) (c v)*rawCov φ W t (e v) (f v)*rawCov φ W t (a v) (d v) +
        rawCov φ W t (a v) (d v)*rawCov φ W t (b v) (e v)*rawCov φ W t (c v) (f v) +
        rawCov φ W t (a v) (d v)*rawCov φ W t (b v) (f v)*rawCov φ W t (c v) (e v) +
        rawCov φ W t (b v) (c v)*rawCov φ W t (d v) (f v)*rawCov φ W t (a v) (e v) +
        rawCov φ W t (a v) (e v)*rawCov φ W t (b v) (d v)*rawCov φ W t (c v) (f v) +
        rawCov φ W t (a v) (e v)*rawCov φ W t (b v) (f v)*rawCov φ W t (c v) (d v) +
        rawCov φ W t (b v) (c v)*rawCov φ W t (d v) (e v)*rawCov φ W t (a v) (f v) +
        rawCov φ W t (a v) (f v)*rawCov φ W t (b v) (d v)*rawCov φ W t (c v) (e v) +
        rawCov φ W t (a v) (f v)*rawCov φ W t (b v) (e v)*rawCov φ W t (c v) (d v)) := by
    funext t v
    unfold wick6 wick4
    ring
  rw [he]
  have hh := ((((((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11).add h12).add h13).add h14)
  unfold Difference Cost at hh ⊢
  exact hh.trans_eq (by ring)


end Wick

end Critical.Trajectory.FirstContact.Outer
