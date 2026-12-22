import Critical.OriginJetGrowth

/-! The derivative of the mask itself is small in the relative
time units of the insertion, and vanishes on the zero set. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originMaskGrowthInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem mask_derivative (z : ℕ → Ω) {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input} {D : Op}
    (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n)) (ch : Chord θ a b w v)
    (cp : Chord θ (fun n => s.potentialAt j (a n) z) (fun n => s.potentialAt j (b n) z)
      (s.potentialAt j w z) D) (hj : j < s.grid.k) (hs : h.Clean j z) (x : UnitTorus) :
    |h.maskRate j z v D x| ≤ gateRate m switch_exists.choose * s.grid.t (j+1) *
      max (‖v.2.1.2.2‖*s.reserve) ‖D‖ := by
  let d (n : ℕ) := (a n).2.1.2.2-(b n).2.1.2.2
  let f (n : ℕ) := s.potentialAt j (a n) z - s.potentialAt j (b n) z
  have hd : Tendsto (fun n => (θ n)⁻¹ • d n) atTop (𝓝 v.2.1.2.2) :=
    ch.vel.snd_nhds.fst_nhds.snd_nhds.snd_nhds
  have hv := mask_chord h hj z ha hb ch cp hs
  have hm := (hd.norm.mul_const s.reserve).max cp.vel.norm
  let R := gateRate m switch_exists.choose * s.grid.t (j+1)
  have he := ((ContinuousMap.evalCLM ℝ x |>.continuous).tendsto _).comp hv.vel
  refine le_of_tendsto_of_tendsto he.abs (hm.const_mul R) ?_
  filter_upwards with n
  let η := max (‖d n‖*s.reserve) ‖f n‖
  have hx : dist (a n).2.1.2.2 (b n).2.1.2.2*s.reserve ≤ η := by
    rw [dist_eq_norm]; exact le_max_left _ _
  have ht := Directional.mask_scaled (ha n) (hb n) hj z switch_exists.choose_spec.1.le
    switch_exists.choose_spec.2 hx (show ‖f n‖ ≤ η from le_max_right _ _) x
  change |(θ n)⁻¹*((ha n).mask j z x - (hb n).mask j z x)| ≤
    R * max (‖(θ n)⁻¹ • d n‖*s.reserve) ‖(θ n)⁻¹ • f n‖
  have hq (u : Op) : ‖(θ n)⁻¹ • u‖ = ‖(θ n)⁻¹‖*‖u‖ := norm_smul _ u
  rw [hq,norm_smul,mul_assoc ‖(θ n)⁻¹‖ ‖d n‖,← mul_max_of_nonneg _ _ (norm_nonneg _),
    mul_left_comm R,abs_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

theorem vanishing (j : ℕ) (z : ℕ → Ω) (v : Input) (D : Op)
    (x : UnitTorus) (hx : h.mask j z x = 0) : h.maskRate j z v D x = 0 := by
  let r := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  let t := m.d.spread r (h.output j z) x + j₀ (m.input W s.grid ⌊A⌋₊ j (restore W z) x)
  rw [h.mask_eq] at hx
  have he : ψ t = 0 := hx
  have hm : IsLocalMin ψ t := .of_forall fun y => he.trans_le (ψ_range y).1
  change fderiv ℝ ψ t (m.d.spread r (h.outputRate j z v D) x) = _
  rw [hm.fderiv_eq_zero,ContinuousLinearMap.zero_apply]

theorem silent (j : ℕ) (z : ℕ → Ω) (v : Input) (D : Op)
    (i : Fin (s.grid.tiles j).n) (hz : z ∉ m.readMask W φ h.data.i s.grid B
      h.data.c h.data.kinetic h.symbol s.rolling_good.2.1.1 j i)
    (x : UnitTorus) (hx : (s.grid.tiles j).label x = i) : h.maskRate j z v D x = 0 := by
  refine h.vanishing j z v D x ?_
  by_contra ht
  apply hz
  have he := m.active_eq W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
    s.rolling_good.2.1.1 j i
  have hr : restore W z ∈ m.active W φ h.data.i s.grid B h.data.c h.data.kinetic
      h.symbol s.rolling_good.2.1.1 j i := by
    rw [active,Paint.active_iff]
    refine ⟨x,hx,?_⟩
    rw [Rule.equation]
    exact ht
  exact he.subset hr

open Shot
theorem scalar_mask (hw : ∀ᶠ u in 𝓝 w, s.Room u) (σ : ℝ) (z : ℕ → Ω)
    (hj : j < s.grid.k) (hz : h.good (j+1) z) (x : UnitTorus) :
    |h.maskRate j z (scalarMove σ) (h.jet (scalarMove σ) s.surface j z) x| ≤
      gateRate m switch_exists.choose * s.grid.t (j+1) *
        ((1+amplification m)^j * (1/σ^2)) := by
  let v := scalarMove σ
  let t (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : Tendsto (fun n => w + t n • v) atTop (𝓝 w) :=
    by simpa using (ht.smul (tendsto_const_nhds (x := v))).const_add w
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.eventually hw)
  let θ (n : ℕ) := t (n+N)
  let a (n : ℕ) := w + θ n • v
  have ha (n : ℕ) : s.Room (a n) := hN _ (Nat.le_add_left N n)
  have hθ : Tendsto θ atTop (𝓝 0) := ht.comp (tendsto_add_atTop_nat N)
  have hn : ∀ᶠ n in atTop, θ n ≠ 0 := .of_forall fun n => by unfold θ t; positivity
  have ch : Chord θ a (fun _ => w) w v := Chord.directional _ hn hθ tendsto_const_nhds
  let D := h.initialJet v s.surface z
  have cp : Chord θ (fun n => s.potentialAt 0 (a n) z) (fun _ => s.potentialAt 0 w z)
      (s.potentialAt 0 w z) D := by
    have hh : (fun n => s.potentialAt 0 (a n) z) = fun n => s.potentialAt 0 w z + θ n • D :=
      funext fun n => h.mass_start σ z hz.1 _ (ha n)
    rw [hh]
    exact Chord.directional _ hn hθ tendsto_const_nhds
  have hh : h.good j z := ⟨hz.1,fun i hi => hz.2 i (Nat.lt_succ_of_lt hi)⟩
  have hc := velocity_chord h z ha (fun _ => h) ch cp hj.le hh.2
  have he := h.mask_derivative z ha (fun _ => h) ch hc hj (hz.2 j (Nat.lt_succ_self j)) x
  have hl := gateRate_nonneg m switch_exists.choose_spec.1.le
  refine he.trans (mul_le_mul_of_nonneg_left (max_le ?_ (h.scalar_growth hw σ z hj.le hh))
    (mul_nonneg hl (s.grid.pos _).le))
  change ‖(0:Lifts.MatrixData)‖*s.reserve ≤ _
  rw [norm_zero,zero_mul]
  have := amplification_nonneg m
  positivity

end Room
end Gauge
end Critical.Shield.Method.Vary
