import Critical.AnnulusAdd

/-! A scale-free factor for the mask variation after one insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularOutputFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 130000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable (hj : j < s.grid.k) (z : ℕ → Ω)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ


private theorem integral_of_limit {K : ℝ} {a : ℕ → UnitTorus → ℝ} {b : UnitTorus → ℝ}
    (δ : Density) {r : ℝ} (hr : 0 < r)
    (hk : 0 ≤ K) (hm : ∀ n, Measurable (a n))
    (hv : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (b x)))
    (hb : ∀ᶠ n in atTop, ∀ x, ‖a n x‖ ≤ K) :
    Integrable (fun y => b y • δ.sectionAt hr y) volume := by
  have hc : Continuous (δ.sectionAt hr) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (δ.continuous hr).comp continuous_swap
  have hh : AEStronglyMeasurable b volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hm n).aestronglyMeasurable)
      (.of_forall hv)
  refine (integrable_const (K*‖δ.kernel hr‖)).mono' (hh.smul hc.aestronglyMeasurable) ?_
  filter_upwards with y
  refine (norm_smul_le (b y) (δ.sectionAt hr y)).trans ?_
  refine mul_le_mul (le_of_tendsto (hv y).norm (hb.mono fun _ hn => hn y)) ?_
    (norm_nonneg _) hk
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => (δ.kernel hr).norm_coe_le_norm (x-y)

private theorem integral_of_quotient {f g : UnitTorus → ℝ} (δ : Density) {r : ℝ} (hr : 0 < r) (hf : Measurable f) {K : ℝ} {F : ℕ → UnitTorus → ℝ}
    (hne : ∀ᶠ n in atTop, θ n ≠ 0) (hk : 0 ≤ K) (hm : ∀ n, Measurable (F n))
    (hv : ∀ x, Tendsto (fun n => (θ n)⁻¹ • (F n x-f x)) atTop
      (𝓝 (g x)))
    (hb : ∀ᶠ n in atTop, ∀ x, |F n x-f x| ≤ |θ n| * K) :
    Integrable (fun y => g y • δ.sectionAt hr y) volume := by
  refine integral_of_limit (a:=fun n x => (θ n)⁻¹ • (F n x-f x))
    δ hr hk (fun n => (measurable_const (a:=(θ n)⁻¹)).smul ((hm n).sub hf)) hv ?_
  filter_upwards [hne,hb] with n hn hh
  intro x
  rw [norm_smul ((θ n)⁻¹) (F n x-f x),Real.norm_eq_abs,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hn)]
  exact hh x

private theorem one_measurable {Z : Type} [MeasurableSpace Z] (c : Choice Z) (z : Z) :
    Measurable (c.F z) :=
  c.measurable.comp measurable_prodMk_left

theorem output_measurable (j : ℕ) (z : ℕ → Ω) : Measurable (h.output j z) := by
  unfold output
  exact one_measurable (h.node j) (restore W z)

theorem integrableOutput_of_limit (v : Input) (D : Operator) {K : ℝ} {F : ℕ → UnitTorus → ℝ}
    (hne : ∀ᶠ n in atTop, θ n ≠ 0) (hk : 0 ≤ K) (hm : ∀ n, Measurable (F n))
    (hv : ∀ x, Tendsto (fun n => (θ n)⁻¹ • (F n x-h.output j z x)) atTop
      (𝓝 (h.outputRate j z v D x)))
    (hb : ∀ᶠ n in atTop, ∀ x, |F n x-h.output j z x| ≤ |θ n| * K) :
    h.IntegrableOutput j z v D :=
  integral_of_quotient (F:=F) (g:=h.outputRate j z v D) m.d
    (Real.sqrt_pos.mpr (s.grid.pos (j+1))) (h.output_measurable j z) hne hk hm hv hb

include hj in
theorem Leg.integrable {h : s.Room w} {z : ℕ → Ω} (l : h.Leg j z θ a D)
    (hs : h.Clean j z) : h.IntegrableOutput j z 0 D := by
  obtain ⟨K,hK,hh⟩ := l.output_bound hj
  exact h.integrableOutput_of_limit (F:=fun n => h.output j (a n)) z 0 D l.ne hK
    (fun n => h.output_measurable j (a n)) (l.output_vel hj hs) hh

theorem physical_integrable (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input) :
    ∀ᵐ z ∂ν₀, ∀ j < s.grid.k, h.good (j+1) z →
      h.IntegrableOutput j z v (h.jet v s.surface j z) := by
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
  filter_upwards [h.raw_chord s.surface_coupled ha (fun _ => h) ch] with z hf
  intro j hj hz
  let D := h.initialJet v s.surface z
  have cv := h.initial_chord ha (fun _ => h) ch hz.1 hf
  have cp : Chord θ (fun n => s.potentialAt 0 (a n) z) (fun _ => s.potentialAt 0 w z)
      (s.potentialAt 0 w z) D := by
    refine ⟨ch.ne,?_,tendsto_const_nhds,cv⟩
    have hh := (hθ.smul cv).add (tendsto_const_nhds (x := s.potentialAt 0 w z))
    rw [zero_smul,zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [hn] with n hn'
    rw [smul_inv_smul₀ hn',sub_add_cancel]
  have hh : h.good j z := ⟨hz.1,fun i hi => hz.2 i (Nat.lt_succ_of_lt hi)⟩
  have hc := velocity_chord h z ha (fun _ => h) ch cp hj.le hh.2

  obtain ⟨K,hK,hb⟩ := node_bound hj z ha (fun _ => h) ch hc
  exact h.integrableOutput_of_limit (F:=fun n => (ha n).output j z) z v _ ch.ne hK
    (fun n => (ha n).output_measurable j z)
    (output_limit h hj z ha (fun _ => h) ch hc (hz.2 j (Nat.lt_succ_self j))) hb

end Room
end Gauge
end Critical.Shield.Method.Vary
