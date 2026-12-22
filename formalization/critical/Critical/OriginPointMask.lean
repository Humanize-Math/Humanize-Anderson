import Critical.OriginNoiseMeter

/-! Localized testing of the mask derivative at the constant Fourier mode. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
open Alarm Alarm.Mass Set

variable {σ κ n : ℝ} {M Y : ℝ}

theorem quadratic_sum {J : Type} (s : Finset J) (V : J → Op) (f : H) :
    quadratic (∑ j ∈ s, V j) f = ∑ j ∈ s, quadratic (V j) f := by
  simp only [quadratic,ContinuousLinearMap.sum_apply,sum_inner]

theorem point_insertion (z : Z)
    (ht : 0 < t) (hn : 0 < n) (hr : Real.sqrt t ≤ σ)
    (hs : 0 < σ) (hu : σ ≤ 1)
    (ht' : a.S = σ^2) (hsym : ∀ i, squareSum (periodicFrequency 1 i) ≤ 128 → a.a.ω i ≤ 256)
    {d : Kinetic} {c : RealAxis.HeatSymbol} {η : ℝ} (hd : 0 < η) (hκ : 0 < κ)
    {p : Medium c d (σ^2) η} (hp : p.Transfer σ κ)
    (he : p.step.R = a.G z) (b : Cover (Real.sqrt t)) (q : C(UnitTorus,ℝ))
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hq : ∀ x, |q x| ≤ D)
    (hY : M/t*(4*D*(20000*volumeGreen η κ)^2*σ^4) = Y)
    (E : Fin b.n → Set Z) (hE : ∀ i, z ∉ E i → ∀ y, b.label y = i → q y = 0) :
    ‖quadratic (Screen.correction M t (cutHeat ht hn) (Screen.multiplication q))
      (waveAt a z 0 : H)‖ ≤
        ∑ i, (E i).indicator (fun _ => Y) z := by
  let T := Screen.multiplication q
  let f := (waveAt a z 0 : H)
  rw [cell_quadratic b,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  let A := cellMap b i (cutHeat ht hn)
  by_cases hz : z ∈ E i
  · rw [indicator_of_mem hz,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    have hg : planeLimit a z A (b.center i) σ (volumeGreen η κ) :=
      planeLimit_of_medium a hs hu hκ ht hn hr b i hd hp z he
    have hk : squareSum (periodicFrequency 1 (0:I)) ≤ 128 := by
      norm_num [squareSum,periodicFrequency,gridPoint]
    have hb : ‖A f‖ ≤ 20000 * volumeGreen η κ * σ^2 :=
      (hg.trio hs hu ht' (volumeGreen_nonneg hd κ) hk hsym).center
    have hh : ‖quadratic T (A f)‖ ≤ 4*D*(20000*volumeGreen η κ)^2*σ^4 := by
      have hp := (norm_nonneg _).trans hb
      refine (norm_inner_le_norm _ _).trans ((mul_le_mul ((T.le_opNorm _).trans
        (mul_le_mul (multiplier_cost q hD hq) hb (norm_nonneg _) hD)) hb
        (norm_nonneg _) (mul_nonneg hD hp)).trans ?_)
      nlinarith only [show 0 ≤ D*(20000*volumeGreen η κ * σ^2)^2 by positivity]
    exact (mul_le_mul_of_nonneg_left hh (div_nonneg hM ht.le)).trans_eq hY
  · have hb : quadratic T (A f) = 0 := cell_null b i (cutHeat ht hn) q (hE i hz) f
    rw [indicator_of_not_mem hz]
    change ‖((M/t:ℝ):ℂ)*quadratic T (A f)‖ ≤ 0
    rw [hb,mul_zero,norm_zero]

end Critical.Shield.Method.Vary.Gauge.Shot

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originPointMaskInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Shot

theorem one_mask (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input)
    {σ : ℝ} (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hs : 0 < σ) (hu : σ ≤ 1) (hπ : 2*Real.pi*σ ≤ 1) (ht : (h.contact hj.le hy).S = σ^2) :
    let a := h.contact hj.le hy
    ∀ᵐ z ∂ν₀, h.good j z →
      ‖quadratic (h.earlierJet j v z) (waveAt a z 0 : H)‖ ≤
        h.totalBill σ j z * h.weightAt v z := by
  intro a
  filter_upwards [h.mask_velocity hw v] with z hq
  intro hz
  rw [earlierJet,quadratic_sum,totalBill,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl' => ?_)
  have hl := Finset.mem_range.mp hl'
  obtain ⟨p,he,hp⟩ := h.face_medium hj hy z hs ht
  have hd : 0 < 10*q.setup.δ := by have := q.setup.pos; positivity
  obtain ⟨hκ,hκ'⟩ := (Alarm.matrix_transfer hd (by unfold heatCost; positivity : 0 ≤ heatCost)).choose_spec
  have hv : p.Transfer σ (transferSlope q) := hκ' hs hu hπ h.cube p hp
  have hsym (i : I) (hi : squareSum (periodicFrequency 1 i) ≤ 128) : a.a.ω i ≤ 256 :=
    (h.cube.upper i).trans (by
      change 3/2*(1+squareSum (periodicFrequency 1 i)) ≤ 256
      linarith only [hi])
  have hr : Real.sqrt (s.grid.t (l+1)) ≤ σ := Real.sqrt_le_iff.mpr ⟨hs.le,
    (s.grid.increasing hl hj.le).trans ((s.grid.onArc hj.le hy).before.trans_eq ht)⟩
  let D := gateRate m switch_exists.choose * s.grid.t (l+1) *
    ((1+amplification m)^l * h.weightAt v z)
  have hD : 0 ≤ D := by
    have := gateRate_nonneg m switch_exists.choose_spec.1.le
    have := amplification_nonneg m
    have := s.grid.pos (l+1)
    have : 0 ≤ h.weightAt v z := (norm_nonneg _).trans (le_max_right _ _)
    unfold D
    positivity
  have hq' := hq l (hl.trans hj) ⟨hz.1,fun i hi => hz.2 i (hi.trans_le hl)⟩
  have hY : q.setup.M/s.grid.t (l+1)*
      (4*D*(20000*volumeGreen (10*q.setup.δ) (transferSlope q))^2*σ^4) =
      maskPrice m*(1+amplification m)^l*σ^4 * h.weightAt v z := by
    have := s.grid.pos (l+1)
    unfold D maskPrice amplification
    field_simp
    ring
  refine (point_insertion a z (s.grid.pos (l+1)) s.rolling_good.2.1.1 hr hs hu ht
    hsym hd hκ hv he (s.grid.tiles l) (h.maskRate l z v (h.jet v s.surface l z))
    q.setup.nonneg hD hq' hY (h.alarmCell l) (h.silent l z v _)).trans_eq ?_
  rw [bill,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    by_cases hz' : z ∈ h.alarmCell l i <;> simp [hz']

end Room
end Gauge
end Critical.Shield.Method.Vary
