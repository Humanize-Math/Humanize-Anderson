import PaperAlignment.FixedCross

/-! Recover means and variances from the estimates for fixed-reference
difference quotients, with one simultaneous choice for all low probes. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {b : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot (-N/100)) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "e" => torusOperatorMode 1
local notation "t₀" => radiusTime (-N/100)

variable {v : Input} {ε : ℝ}

theorem matrix_means (hw : ∀ᶠ u in 𝓝 w, g.Room u) (he : 0 < ε)
    (hm : ∀ k, lowProbe k → ∀ᶠ u in 𝓝[>] (0:ℝ), |∫ z, p.modeSecant h v k u z ∂ν₀| ≤ ε) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k, lowProbe k → |(∫ z, p.atMatrix w.2.1 k (w+u • v) z ∂ν₀) -
        (∫ z, p.observedMode k w z ∂ν₀)| ≤ (2*ε)*u := by
  let H := fun u k => |(∫ z, p.atMatrix w.2.1 k (w+u • v) z ∂ν₀) -
      (∫ z, p.observedMode k w z ∂ν₀)| ≤ (2*ε)*u
  have ht : Tendsto (fun u:ℝ => w+u • v) (𝓝 0) (𝓝 w) := by
    simpa using (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun u:ℝ => w+u • v)).tendsto 0
  have hh (k) (hk : lowProbe k) : ∀ᶠ u in 𝓝[>] (0:ℝ), H u k := by
    have h₀ := p.secant_fixed h hw he (F:=fun _ => 1) (k:=k) (v:=v) measurable_const
      zero_le_one (fun _ => (abs_one (α:=ℝ)).le) (by simpa only [one_mul] using hm k hk)
    filter_upwards [h₀,(ht.eventually (matrix_open h hw)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu hi hn
    have ht' : 0 < u := hn
    have hx := (p.atMatrix_lp hi.1 hi.2.2.1 k).integrable (by norm_num)
    simp only [one_mul,integral_div,integral_sub hx (p.mode_finite k w),abs_div,
      abs_of_pos ht',div_le_iff₀ ht'] at hu
    exact hu
  have h₁ : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i j, H u (Difference.direction i j) ∧
      H u (-Difference.direction i j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (hh _ (Or.inr ⟨i,j,Or.inl rfl⟩)).and (hh _ (Or.inr ⟨i,j,Or.inr rfl⟩))
  filter_upwards [hh 0 (Or.inl rfl),h₁] with u hu hf
  rintro k (rfl | ⟨i,j,hk|hk⟩)
  · exact hu
  · rw [hk];exact (hf i j).1
  · rw [hk];exact (hf i j).2

theorem matrix_variance (hw : ∀ᶠ u in 𝓝 w, g.Room u) (he : 0 < ε)
    (hc : ∀ᶠ u in 𝓝[>] (0:ℝ),
        |∫ z, p.diagCenteredMode w z*p.modeSecant h v 0 u z ∂ν₀| ≤ ε) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), |variance (p.atMatrix w.2.1 0 (w+u • v)) ν₀ -
      variance (p.observedMode 0 w) ν₀| ≤ 3*(2*ε)*u := by
  obtain ⟨C,hC,hb⟩ := p.matrix_second h
  obtain ⟨L,hL,h₀⟩ := p.uniform_mode
  have hf (z) : |p.diagCenteredMode w z| ≤ L+L := by
    unfold diagCenteredMode
    refine (abs_sub ..).trans (add_le_add (h₀ _ _ _) ?_)
    rw [←Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact h₀ _ _ z)).trans_eq (by simp)
  have ht : Tendsto (fun u:ℝ => w+u • v) (𝓝 0) (𝓝 w) := by
    simpa using (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun u:ℝ => w+u • v)).tendsto 0
  let a := (refSum t₀ (kinetic w.2.1) 0)^2
  refine fixed_variance (C:=a^2*C*‖v‖^2) (Y:=fun u => p.atMatrix w.2.1 0 (w+u • v))
    (p.mode_lp 0 w) (by positivity : 0 < 2*ε) ?_
    (p.secant_fixed h hw he (p.centered_meas w) (add_nonneg hL hL) hf hc)
  filter_upwards [(ht.eventually (matrix_open h hw)).filter_mono nhdsWithin_le_nhds]
    with u hu
  refine ⟨p.atMatrix_lp hu.1 hu.2.2.1 _,?_⟩
  have hi := (hb hu.1 0 w.2.1 hu.2.2.1 (matrix_open h hw).self_of_nhds.2.2.2).1
  rw [p.atMatrix_self h,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    mul_pow |u| ‖v‖,sq_abs] at hi
  refine hi.trans_eq ?_
  unfold a
  ring

end Shot
end Gauge
end Critical.Shield.Method.Vary
