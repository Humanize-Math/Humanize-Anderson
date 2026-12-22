import PaperAlignment.EarlierBriefWarmCosts
import PaperAlignment.EarlierBriefWarmMist
import PaperAlignment.EarlierSplitComplex

/-! Intermediate physical tails at arbitrary fixed positive integer moment order. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniOrderUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

local notation "EP" => Op × Input × (ℕ → Op)
local notation "CRow" => C(UnitTorus,ℝ)
local notation "obs" => s.grid.firstFace y
local notation "n₀" => (⌊A⌋₊:ℝ)
variable {v : ℕ → Ω} {X : TangentV} {O : EP}
variable {σ : ℝ} {a : EarlierDrift} {x : UnitTorus} {p : PT}
open SignedKernel

variable {H₁ ξ : ℝ} {d} {e}

theorem uni_order_envelope {ρ : ℕ} (hρ : ρ ≠ 0) (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (h : d.ThermalReserve (2*ρ))
    (hv : TrialBudget s w (r₀) X H₁) (hs : scaling w A (r₀) X ≤ H₁) :
    ∃ U : (ℕ → Ω) → ℝ,
      Bound ν₀ ρ U (((s.grid.k:ℝ)+1)*(2*(Real.exp ((historyExponent m+39)*A)*H₁))) ∧
      ∀ᵐ z ∂ν₀, 0 ≤ U z ∧ ∀ j ≤ s.grid.k, z ∈ d.room.self_of_nhds.safe j →
        scaling w A (r₀) X*‖d.state hi X z j‖ ≤ U z := by
  classical
  let I := Finset.range (s.grid.k+1)
  let c := Real.exp ((historyExponent m+39)*A)*H₁
  have hh (j) (hj : j ∈ I) : ∃ U : (ℕ → Ω) → ℝ, Bound ν₀ ρ U (2*c) ∧
      ∀ᵐ z ∂ν₀, 0 ≤ U z ∧ (z ∈ d.room.self_of_nhds.safe j →
        (scaling w A (r₀) X)*‖d.state hi X z j‖ ≤ U z) := by
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h₁ := (h.jet X j hj').mono (show Real.exp ((historyExponent m+10)*A)*‖forward (r₀) w.2.1.2.1 X‖ ≤ c from by
      refine (mul_le_mul_of_nonneg_left hv.full (Real.exp_pos _).le).trans ?_
      unfold c
      rw [←mul_assoc, ←Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [s.pos])) hv.nn)
    have h₂ := (h.response X hi j hj').mono
      (show Real.exp ((historyExponent m+39)*A)*scaling w A (r₀) X ≤ c from mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le)
    obtain ⟨U,hU,hu⟩ := h₁.sub h₂ (by omega)
    refine ⟨U,(hU.limit (by omega : ρ ≤ 2*ρ)).mono (by rw [two_mul]),?_⟩
    filter_upwards [hu,(ae_restrict_iff' (d.room.self_of_nhds.safe_meas hj')).mp
      (d.state_scale (X:=X) hi hj')] with z hz he
    exact ⟨(norm_nonneg _).trans hz,fun hz' => (he hz').trans_le hz⟩
  choose! U hU hu using hh
  have hh' := Bound.sum (C:=fun _ => 2*c) (T:=U) hρ I hU
  simp only [Finset.sum_const,nsmul_eq_mul] at hh'
  have he : (I.card:ℝ) = (s.grid.k:ℝ)+1 := by simp [I]
  rw [he] at hh'
  refine ⟨_,hh',?_⟩
  filter_upwards [(ae_ball_iff I.countable_toSet).mpr hu] with z hz
  have hn := fun j hj => (hz j hj).1
  refine ⟨Finset.sum_nonneg hn,?_⟩
  intro j hj hsafe
  have hj' : j ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  exact ((hz j hj').2 hsafe).trans (Finset.single_le_sum (f:=fun i => U i z) hn hj')


theorem uni_order_tail_window {ρ : ℕ} (hρ : ρ ≠ 0) (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (e : s.Shot y) (hr : Regime C N θ)
    (ho : Room.WindowResponse d.room.self_of_nhds (d.motion hi X).response (d.motion hi X).off)
    (h : d.ThermalReserve (2*ρ)) {H₁ δ : ℝ}
    (hv : TrialBudget s w (r₀) X H₁) (hs : scaling w A (r₀) X ≤ H₁)
    (hξ : historyExponent m + K + 80 ≤ ξ)
    (hA : 10 ≤ A) (hn : 4*q.setup.loss.K ≤ A)
    (ht : focusTailRate q A δ ξ s.startTime ≤ 3*Real.exp ((13-ξ)*A)) :
    ∃ U : (ℕ → Ω) → ℝ, Bound ν₀ ρ U (Real.exp (-K*A)*H₁) ∧
      ∀ᵐ z ∂ν₀, 0 ≤ U z ∧ (z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
        ∀ j ∈ Finset.Ico (ind i) (s.grid.firstFace y),
        d.focusTail hi X z δ ξ j ≤ U z/scaling w A (r₀) X) := by
  let t := focusTailRate q A δ ξ s.startTime
  have hc := earlier_jet_coeff_nn q (le_refl 0) (le_refl 0)
  have he := s.startTime_pos
  have ht' : 0 ≤ t := by unfold t focusTailRate; positivity
  have hH := hv.nn
  obtain ⟨U,hU,hu⟩ := d.uni_order_envelope hρ hi X h hv hs
  have hn' : (s.grid.k:ℝ)+1 ≤ Real.exp A := by
    refine (add_le_add s.grid.count le_rfl).trans ?_
    have he := Real.add_one_le_exp (A/2)
    rw [show A = A/2+A/2 by ring,Real.exp_add]
    refine le_trans ?_ (mul_self_le_mul_self (by linarith only [hA]) he)
    linarith only [mul_le_mul_of_nonneg_right hn s.pos.le,s.pos]
  have hB := ((Bound.constant (μ:=ν₀) (p:=ρ) (x:=H₁) (Real.norm_of_nonneg hH).le).add
    hU hρ).scale t
  rw [Real.norm_of_nonneg ht'] at hB
  refine ⟨_,hB.mono (earlier_focus_tail_pay hA hn' (historyExponent_nonneg m) hH hξ ht' ht),?_⟩
  have hm := d.room.self_of_nhds.safe_meas e.bound
  filter_upwards [hu,(ae_restrict_iff' hm).mp (d.point_follows e hi hr ho)] with z hz hf
  obtain ⟨hU₀,hj⟩ := hz
  refine ⟨mul_nonneg ht' (add_nonneg hH hU₀),?_⟩
  intro hz j hj'
  obtain ⟨hl,hu'⟩ := Finset.mem_Ico.mp hj'
  have hw (l) (hl : l ≤ s.grid.firstFace y) : z ∈ d.room.self_of_nhds.safe l := by
    intro hh
    rcases hh with hh | hh
    · exact hz (Or.inl hh)
    obtain ⟨j,hj,hv⟩ := mem_iUnion₂.mp hh
    exact hz (Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hl),hv⟩))
  have hs₀ (l) (hl : l ≤ s.grid.firstFace y) :=
    (hj l (hl.trans e.bound) (hw l hl)).trans (le_add_of_nonneg_left hH)
  exact (trial_earlier_focus_prefix_budget (δ:=δ) (ξ:=ξ) (hu'.trans_le e.bound) hl hu'.le
    (hf hz) (hv.drift.trans (le_add_of_nonneg_right hU₀)) hs₀).trans_eq (mul_div_assoc _ _ _).symm


/-- The participating history exponent necessarily grows in the calibrated small coupling limit.
This leaves room for any fixed exponential accuracy chosen before calibration. -/
theorem uni_history_capacity (K₂ : ℝ) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ (q : Plan β) (m : Method q.setup), q.δ ≤ β →
      2*K₂ ≤ historyExponent m := by
  let L := switch_exists.choose
  have hL : 0 < L := switch_exists.choose_spec.1
  let T := 1+|K₂|
  have hT : 0 < T := by unfold T; positivity
  have ht : K₂ ≤ T := (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  have he : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ L^2/(10*T) :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by positivity))
  filter_upwards [he] with β hβ q m hd
  let δ := 10*q.setup.δ
  have hδ : 0 < δ := mul_pos (by norm_num) q.setup.pos
  have hu : δ ≤ 1/8 := q.setup.small
  have h₀' : 1 ≤ q.setup.loss.K :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : 1 ≤ q.setup.M := (by norm_num : (1:ℝ) ≤ 24).trans q.setup.amp
  have h₂ : 1 ≤ 17/δ := (one_le_div hδ).mpr (by linarith only [hu])
  have hm := m.pos
  have h₃ : 1 ≤ 2*m.H+1+6*δ := by linarith only [hm,hδ]
  have h₄ : T*δ ≤ L^2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 10*T)).mp (hd.trans hβ)
    change T*(10*q.δ) ≤ L^2
    linarith only [hh]
  have h₅ : 2*T ≤ 2*L*(L/δ) := by
    rw [←mul_div_assoc]
    exact (le_div_iff₀ hδ).mpr (by linarith only [h₄])
  have hs : 2*T ≤ gateRate m L :=
    h₅.trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left
      (div_nonneg hL.le hm.le)).trans (le_mul_of_one_le_right
        (add_nonneg (div_nonneg hL.le hm.le) (div_nonneg hL.le hδ.le)) (one_le_mul_of_one_le_of_one_le h₂ h₃)))
          (by positivity))
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans (hs.trans
    ((le_mul_of_one_le_left (gateRate_nonneg m hL.le) h₁).trans
      (le_mul_of_one_le_right (amplification_nonneg m) h₀')))

end Board
end Gauge
end Critical.Shield.Method.Vary
end