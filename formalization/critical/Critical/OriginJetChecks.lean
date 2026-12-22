import Critical.OriginMassRates
import Critical.ModulationTests

/-! The two-sided trial estimates hold over the whole sliding
grid. Only the length used for counting layers is rounded. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originChecksInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P
open Outer Charge

def layerFee (s : Gauge W φ m B A) (t b : ℝ) :=
  (t*(2*(q.setup.potential/s.startTime)))^2*81*Real.sqrt (Real.exp (-b*A))

theorem fee_limit (hu : A ≤ -w.1) {t : ℝ} (ht : 0 < t) (b : ℝ) :
    layerFee s t b ≤ t^2/h.data.i.ε^4*historyFactor q (2+1) B * Real.exp (-(b/2)*A) := by
  have he : Real.sqrt (Real.exp (-b*A)) = Real.exp (-(b/2)*A) := by
    rw [Real.sqrt_eq_rpow,← Real.exp_mul]
    congr 1
    ring
  have hi := h.data.i.positive
  have ha := q.setup.bound
  have hc := s.startTime_pos
  have hg : t*(2*(q.setup.potential/s.startTime)) ≤
      t/h.data.i.ε^2*(2*q.setup.potential*(8*(2+1+B+1)*Real.exp 2)) := by
    refine le_trans (b := t/h.data.i.ε^2*(2*((q.setup.potential/s.startTime)*h.data.i.ε^2)))
      (le_of_eq (by field_simp;ring)) ?_
    rw [mul_assoc (2:ℝ) q.setup.potential]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.mass_spread hu)
      (by norm_num)) (by positivity)
  rw [layerFee,he]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg 2)
    (by norm_num : (0:ℝ) ≤ 81)).trans_eq ?_
  unfold historyFactor
  ring

theorem layer_split (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (z : ℕ → Ω) :
    let a := h.contact hj hy
    let V := Seed.copy W 0
    (a.S:ℂ) • (a.bare z-freeNoise φ V h.data.i h.data.g z+massDrift h.data.c) =
      Density.clipOperator φ V h.data.i B a.S z -
        ∑ l ∈ Finset.range j, (a.S:ℂ) • h.layerDelta l z := by
  intro a V
  have he : a.bare z = -s.potentialAt 0 w z - ∑ l ∈ Finset.range j, h.layerDelta l z := by
    simp_rw [h.layer_eq]
    rw [Finset.sum_range_sub (fun l => s.potentialAt l w z),h.potential,h.potential]
    change -(a.b.V z) = _ - (a.b.V z - _)
    abel
  rw [he,h.start_restore,← Finset.smul_sum,← Density.clip_subtract (c:=h.data.c),
    show h.noise z = φ.sample V h.data.i.ε z from rfl,
    show h.data.g = coupling h.data.i.strength h.data.i.ε from rfl]
  simp only [smul_add,smul_sub]
  abel

theorem shifted_checks (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
    A ≤ -w.1 → 1 ≤ A*h.data.g^2 → h.data.g^2 ≤ 64/A →
    ∀ {j : ℕ} (hj : j ≤ s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    h.Activation j (Real.exp (-b*A)) →
    let a := h.contact hj hy
    let T := amplitudeSq h.data.i a.S h.data.g
    h.data.i.ε^2 ≤ a.S → a.S^2/h.data.i.ε^4 ≤ A^(1/8:ℝ) →
    T ≤ 1 ∧ ∀ k, squareSum (periodicFrequency 1 k) ≤ 128 →
      Checks k φ (Seed.copy W 0) h.data.i a (Real.sqrt a.S) (waveFactor φ*Real.sqrt T)
        (T^2/a.S) (doubleFactor φ*T/a.S) h.data.g h.data.c := by
  let C := 1+8*waveFactor φ
  let H₀ := historyFactor q (2+1) B
  filter_upwards [eventually_ge_atTop (2*(φ.radius+3)),
    clip_rate (C^2) (clippingCost φ B),
    history_rate ((C*8000000)^2) H₀ q.setup.loss.K hb (sq_nonneg _)]
      with A hn hc' hh'
  intro s w h hA hg hq j hj y hy ha a T hu hx
  let V := Seed.copy W 0
  have hi := point_clear φ (hn.trans hA) h.data
  have hi' : h.data.i.ε * φ.radius < 1 / 2 := by linarith only [hi,h.data.i.positive]
  have hl : 1 ≤ a.S^2/h.data.i.ε^4 := by
    have hh := (one_le_div (sq_pos_of_pos h.data.i.positive)).mpr hu
    exact (one_le_pow₀ (n := 2) hh).trans_eq (by ring)
  have he : T = h.data.g^2*(a.S^2/h.data.i.ε^4) := by unfold T amplitudeSq; ring
  obtain ⟨ha',hclip⟩ := hc' (sq_pos_of_pos h.data.g_positive) hq hl hx
  have han : T ≤ 1 := he.trans_le ha'
  have hhist := hh' hg hl (Nat.cast_nonneg j) ((Nat.cast_le.mpr hj).trans s.grid.count)
    (show 0 ≤ layerFee s a.S b by unfold layerFee; positivity)
    (h.fee_limit hA a.positive b)
  rw [← he] at hclip hhist
  have hD := φ.exists_initialNoiseTest_scale.choose_spec.2 _ h.data.i.positive hi
  have hdc : Density.Small (Seed.product P) (Density.clipWeight φ V h.data.i B a.S)
      (clippingCost φ B*T^6) := Density.clip_small φ V h.data.i (s.start 0).hb hu hD
  have hsp : Sparse (Seed.product P) (Density.clipOperator φ V h.data.i B a.S)
      (Real.sqrt (clippingCost φ B*T^6)) :=
    ⟨Real.sqrt_nonneg _,_,_,hdc,Density.clip_bounds φ V h.data.i B a.S,
      (Real.sq_sqrt hdc.positive).symm.le⟩
  refine ⟨han,fun k hk => ?_⟩
  have hl' (l) (hl : l < j) :=
    m.increase_modulated W φ h.data.i s.grid B h.data.c h.data.kinetic
      h.symbol s.rolling_good.2.1.1 l (hl.trans_le hj) (Real.exp_pos _).le a.positive
      ((s.grid.increasing hl hj).trans (s.grid.onArc hj hy).before) (-k)
      (negative_small k hk) (ha l hl) (h.layer_bound l (hl.trans_le hj))
  refine collected k φ V h.data.i a (T := fun l z => (a.S:ℂ) • h.layerDelta l z)
    h.cube rfl hi' hk rfl (hsp.commuting (Real.sqrt_nonneg _) ?_) hl'
    (h.layer_split hj hy) ?_
  · intro z
    rw [Density.clipOperator,bracket_scale,shift_commutes,smul_zero]
  · exact trial_price (by unfold waveFactor; positivity) hdc.positive
      (show 0 ≤ layerFee s a.S b by unfold layerFee; positivity)
      (Nat.cast_nonneg _) han hclip hhist

end Room
end Gauge
end Critical.Shield.Method.Vary
