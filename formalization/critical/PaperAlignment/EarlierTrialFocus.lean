import PaperAlignment.EarlierTrialBudget

/-! Scaled two-sample comparison. Only the kinetic coordinate contributes to the short prefix estimate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialFocus0Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {V : Input} {γ η Z E K' : ℝ} {e}
variable {X : TangentV} {H₁ : ℝ}
local notation "σ₀" => scaling w A (r₀) X

theorem trial_earlier_focus_envelope (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (h : d.ThermalReserve 256)
    (hv : TrialBudget s w (r₀) X H₁) (hs : scaling w A (r₀) X ≤ H₁) :
    ∃ U : (ℕ → Ω) → ℝ,
      Bound ν₀ 128 U (((s.grid.k:ℝ)+1)*(2*(Real.exp ((historyExponent m+39)*A)*H₁))) ∧
      ∀ᵐ z ∂ν₀, 0 ≤ U z ∧ ∀ j ≤ s.grid.k, z ∈ d.room.self_of_nhds.safe j →
        scaling w A (r₀) X*‖d.state hi X z j‖ ≤ U z := by
  classical
  let I := Finset.range (s.grid.k+1)
  let c := Real.exp ((historyExponent m+39)*A)*H₁
  have hh (j) (hj : j ∈ I) : ∃ U : (ℕ → Ω) → ℝ, Bound ν₀ 128 U (2*c) ∧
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
    obtain ⟨U,hU,hu⟩ := h₁.sub h₂ (by decide)
    refine ⟨U,(hU.limit (by decide)).mono (by rw [two_mul]),?_⟩
    filter_upwards [hu,(ae_restrict_iff' (d.room.self_of_nhds.safe_meas hj')).mp
      (d.state_scale (X:=X) hi hj')] with z hz he
    exact ⟨(norm_nonneg _).trans hz,fun hz' => (he hz').trans_le hz⟩
  choose! U hU hu using hh
  have hh' := Bound.sum (C:=fun _ => 2*c) (T:=U) (by decide : (128:ℕ) ≠ 0) I hU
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

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialFocus1Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {V : Input} {γ η Z E K' : ℝ} {e}

theorem trial_earlier_focus_prefix_budget {δ H₁ : ℝ} {hi : i ≤ endIndex} {X : TangentV}
    (hj : j < s.grid.k) (hl : ind i ≤ j) (hu : j ≤ s.grid.firstFace y)
    (hf : d.room.self_of_nhds.Follows z (passing w A (r₀) X) (d.state hi X z)
      (ind i) (s.grid.firstFace y))
    (hv : ‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ H₁)
    (hs : ∀ l ≤ s.grid.firstFace y, scaling w A (r₀) X*‖d.state hi X z l‖ ≤ H₁) :
    d.focusTail hi X z δ ξ j ≤ focusTailRate q A δ ξ s.startTime * (H₁/scaling w A (r₀) X) := by
  let σ := scaling w A (r₀) X
  let V := passing w A (r₀) X
  have hσ : 0 < σ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have ht (l) (hl : l ≤ s.grid.firstFace y) : ‖d.state hi X z l‖ ≤ H₁/σ := (le_div_iff₀' hσ).mpr (hs l hl)
  refine earlier_focus_tail hj ?_ (ht j hu) ?_
  · change ‖(-σ⁻¹) • (kinetic (forward (r₀) w.2.1.2.1 X).2.1)‖ ≤ H₁/σ
    rw [norm_smul,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr hσ.le),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hσ.le)
  have he : d.state hi X z j - d.state hi X z (ind i) = d.earlierFrozenPrefix hi X z j :=
    d.room.self_of_nhds.charges z V _ hf hl hu
  rw [←he,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ht _ hu) (ht _ (hl.trans hu)))

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialFocus2Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {V : Input} {γ η Z E K' : ℝ} {e}

theorem trial_earlier_focus_tail_window (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (e : s.Shot y) (hr : Regime C N θ)
    (ho : Room.WindowResponse d.room.self_of_nhds (d.motion hi X).response (d.motion hi X).off)
    (h : d.ThermalReserve 256) {H₁ δ : ℝ}
    (hv : TrialBudget s w (r₀) X H₁) (hs : scaling w A (r₀) X ≤ H₁)
    (hξ : historyExponent m + K + 80 ≤ ξ)
    (hA : 10 ≤ A) (hn : 4*q.setup.loss.K ≤ A)
    (ht : focusTailRate q A δ ξ s.startTime ≤ 3*Real.exp ((13-ξ)*A)) :
    ∃ U : (ℕ → Ω) → ℝ, Bound ν₀ 128 U (Real.exp (-K*A)*H₁) ∧
      ∀ᵐ z ∂ν₀, 0 ≤ U z ∧ (z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
        ∀ j ∈ Finset.Ico (ind i) (s.grid.firstFace y),
        d.focusTail hi X z δ ξ j ≤ U z/scaling w A (r₀) X) := by
  let t := focusTailRate q A δ ξ s.startTime
  have hc := earlier_jet_coeff_nn q (le_refl 0) (le_refl 0)
  have he := s.startTime_pos
  have ht' : 0 ≤ t := by unfold t focusTailRate; positivity
  have hH := hv.nn
  obtain ⟨U,hU,hu⟩ := d.trial_earlier_focus_envelope hi X h hv hs
  have hn' : (s.grid.k:ℝ)+1 ≤ Real.exp A := by
    refine (add_le_add s.grid.count le_rfl).trans ?_
    have he := Real.add_one_le_exp (A/2)
    rw [show A = A/2+A/2 by ring,Real.exp_add]
    refine le_trans ?_ (mul_self_le_mul_self (by linarith only [hA]) he)
    linarith only [mul_le_mul_of_nonneg_right hn s.pos.le,s.pos]
  have hB := ((Bound.constant (μ:=ν₀) (p:=128) (x:=H₁) (Real.norm_of_nonneg hH).le).add
    hU (by decide)).scale t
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

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialFocus3Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {V : Input} {γ η Z E K' : ℝ} {e}
variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}
open scoped ENNReal

theorem trial_jump_mist_one (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (e : s.Shot y) (hr : Regime C N θ)
    (ho : Room.WindowResponse d.room.self_of_nhds (d.motion hi X).response (d.motion hi X).off)
    (hl : (ind i) ≤ s.grid.firstFace y)
    (h : d.ThermalReserve 256) {H₁ : ℝ} (hv : TrialBudget s w (r₀) X H₁)
    (hA : 10 ≤ A) (hn : 4*q.setup.loss.K ≤ A)
    (hδ : 20*(historyExponent m+82)/earlierDecay q ≤ A) :
    ∃ U : (ℕ → Ω) → ℝ, Bound ν₀ 128 U (Real.exp (-2*A)*H₁) ∧
      ∀ᵐ z ∂ν₀, z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) → d.jumpMist y hi X z ≤ U z := by
  have hH := hv.nn
  by_cases hv' : forward (r₀) w.2.1.2.1 X = 0
  · exact ⟨_,(Bound.zero (H:=ℝ)).mono (by positivity),d.jump_mist_idle hi X e hr ho hl hv'⟩
  let ξ := historyExponent m + 82
  let t := 2*Real.exp (-(earlierDecay q/2*(A^2/10)))
  have ht' : 0 ≤ t := by unfold t; positivity
  have hξ : historyExponent m + 2 + 80 ≤ ξ := by unfold ξ;linarith only []
  have ht : t ≤ 3*Real.exp ((13-ξ)*A) := by
    have hδ₀ : 0 < earlierDecay q := (Room.compact_pulse q).choose_spec.choose_spec.2.1
    refine mul_le_mul (by norm_num : (2:ℝ) ≤ 3) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by norm_num)
    unfold ξ
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ₀).mp hδ) s.pos.le,s.pos]
  have hs := hv.scale hv'
  obtain ⟨U,hU,hu⟩ := d.trial_earlier_focus_envelope hi X h hv hs
  have hn' : (s.grid.k:ℝ)+1 ≤ Real.exp A := by
    refine (add_le_add s.grid.count le_rfl).trans ?_
    have he := Real.add_one_le_exp (A/2)
    rw [show A = A/2+A/2 by ring,Real.exp_add]
    refine le_trans ?_ (mul_self_le_mul_self (by linarith only [hA]) he)
    linarith only [mul_le_mul_of_nonneg_right hn s.pos.le,s.pos]
  have hB := ((Bound.constant (μ:=ν₀) (p:=128) (x:=H₁) (Real.norm_of_nonneg hH).le).add
    hU (by decide)).scale t
  rw [Real.norm_of_nonneg ht'] at hB
  refine ⟨_,hB.mono (earlier_focus_tail_pay hA hn' (historyExponent_nonneg m) hH hξ ht' ht),?_⟩
  have hm := d.room.self_of_nhds.safe_meas e.bound
  filter_upwards [hu,(ae_restrict_iff' hm).mp (d.point_follows e hi hr ho)] with z hz hf
  obtain ⟨hU₀,hj⟩ := hz
  intro hz
  have hw (l) (hl : l ≤ s.grid.firstFace y) : z ∈ d.room.self_of_nhds.safe l := by
    intro hh
    rcases hh with hh | hh
    · exact hz (Or.inl hh)
    obtain ⟨j,hj,hv⟩ := mem_iUnion₂.mp hh
    exact hz (Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hl),hv⟩))
  have hs₀ (l) (hl : l ≤ s.grid.firstFace y) :=
    (hj l (hl.trans e.bound) (hw l hl)).trans (le_add_of_nonneg_left hH)
  exact jump_operator_estimate (e:=e) hl (hf hz) hs₀

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialFocus4Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {V : Input} {γ η Z E K' : ℝ} {e}
variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}
variable {hk : k < endIndex} {ν : ℝ}

theorem trial_jump_mist_all (d : Board s w N θ M) (hk : k < endIndex)
    (X : TangentV) (e : s.Shot y) (hr : Regime C N θ)
    (ho : ∀ i, ∀ hi : i ≤ endIndex, Room.WindowResponse d.room.self_of_nhds
      (d.motion hi X).response (d.motion hi X).off)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (h : d.ThermalReserve 256) {H₁ : ℝ} (hv : TrialBudget s w (r₀) X H₁)
    (hA : 10 ≤ A) (hn : 4*q.setup.loss.K ≤ A) (hN : 100 ≤ Real.log N)
    (hδ : 20*(historyExponent m+82)/earlierDecay q ≤ A) :
    d.JumpMistPaid y hk X ν n (d.paperMajor X H₁ k) := by
  let I := Fin (2*(2*n)+1)
  have hi (j : I) : candidate θ (chosenPower ν) k j ≤ endIndex :=
    (candidate_le (p := chosenPower ν) (θ := θ) (k := k) j.val).trans hk.le
  have hh (j : I) := d.trial_jump_mist_one (hi j) X e hr (ho _ (hi j))
    ((d.level_le hk.le (candidate_le _) hr).trans (d.shot_between hk hl hu).2.1)
    h hv hA hn hδ
  choose T hT ht using hh
  have hb := Bound.uniform_sum (T:=fun j z => ‖T j z‖) (by decide)
    Finset.univ (fun j _ => (hT j).norm)
  have hm := hb.scale (Real.exp A)
  rw [Finset.card_univ,show Fintype.card I = 2*(2*n)+1 from Fintype.card_fin _,
    Real.norm_of_nonneg (Real.exp_pos _ ).le,mul_left_comm (Real.exp A),←mul_assoc (Real.exp A),
    ←Real.exp_add,show A + -2*A = -A by ring] at hm
  refine ⟨_,hm.mono (mul_le_mul_of_nonneg_left
    (d.floor_le_paperMajor hk.le X (hv.nn) hN) (by positivity)),?_⟩
  filter_upwards [ae_all_iff.mpr ht] with z hz hs j
  have ht₀ := (hz j hs).trans ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm)
  refine ht₀.trans ((Finset.single_le_sum (f:=fun i => ‖T i z‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans ?_)
  dsimp only
  rw [smul_eq_mul,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_comm (Real.exp A),
    mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  exact (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm

theorem trial_jump_mist_physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hh : 103 < m.H)
    (B M θ ν : ℝ) (n : ℕ) :
    ∀ᶠ N in atTop, ∀ {A C y J : ℝ} {x₀ : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x₀,0) N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      ∀ (X : TangentV) (_e : s.Shot y) {H : ℝ},
      TrialBudget s (-A,x₀,0) (Tangent.Radii.radius N A θ 0) X H →
      d.JumpMistPaid y hk X ν n (d.paperMajor X H k) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (Room.RawMotion.window_response W φ m B)
  filter_upwards [reserve_even (by decide : 0 < 128) W φ m B hh,
    eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius),eventually_ge_atTop (10:ℝ),
    eventually_ge_atTop (4*q.setup.loss.K),Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ)),
    eventually_ge_atTop (20*(historyExponent m+82)/earlierDecay q)] with N h₃ h₄ h₅ h₆ h₇ h₈ h₉
  intro A C y J x₀ s d k hk hr hx hl hu X e H hX
  have hw : A/2 ≤ - -A := (half_le_self s.pos.le).trans_eq (neg_neg A).symm
  have hv : ‖x₀.2.1‖ ≤ 1 := by
    have hg := nonneg_of_mul_nonneg_left (Real.pi_pos.le.trans hx.strength.1)
      (Real.sqrt_pos.mpr s.pos)
    have hsqrt : 8 ≤ Real.sqrt A := (Real.le_sqrt (by norm_num) s.pos.le).mpr
      (by norm_num; linarith only [s.large])
    rw [Real.norm_of_nonneg hg]
    have hh : x₀.2.1 * Real.sqrt A ≤ 8 :=
      hx.strength.2.trans (by linarith only [Real.pi_le_four])
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact hh.trans hsqrt) (Real.sqrt_pos.mpr s.pos)
  have hε : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
      let r := d.room.self_of_nhds
      have hu' : r.data.i.ε = Real.exp (-(-(-A))) := record_scale r.pos x₀
      rw [hu',Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
      linarith only [d.fit.low,h₅,hw,Real.add_one_le_exp (- -A)]
  exact d.trial_jump_mist_all hk X e hr (fun i hi =>
    hT A (h₄.trans d.fit.low) d.room.self_of_nhds d.room hε (d.motion hi X)) hl hu
    (h₃ d hw hv) hX (h₆.trans d.fit.low) (h₇.trans d.fit.low) h₈ (h₉.trans d.fit.low)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialFocus5Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {V : Input} {γ η Z E K' : ℝ} {e}
variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}

theorem trial_earlier_focus_limits (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (family : Alarm.Family m)
    (B M K₂ θ Z : ℝ) (n : ℕ) (g : EarlierDrift) (hZ : 30 ≤ Z) :
    let f := largePower θ (chosenPower Z) (2*n)
    ∀ᶠ N in atTop, ∀ {A C y J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → w ∈ Plate β J A → ‖w.2.1.2.1‖ ≤ 1 → d.ThermalReserve 256 →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
      ∀ (X : TangentV) (e : s.Shot y) {g₀ : TrueRule q} (_t : d.TrueTable hk e X Z n g₀ K₂) {H : ℝ},
      TrialBudget s w (Tangent.Radii.radius N A θ 0) X H →
      scaling w A (Tangent.Radii.radius N A θ 0) X ≤ H →
      ∀ a : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k a
        let hi : i ≤ Tangent.Radii.count N A θ := (candidate_le _).trans hk.le
        let B₀ := d.paperMajor X H k
        (∀ x : UnitTorus, d.SideFund y hi X x g
          (focusSideBill g A f B₀ K₂ (scaling w A (Tangent.Radii.radius N A θ 0) X))) ∧
        ∀ (b : UnitTorus) {U E : ℝ}, Real.exp y ≤ U → Real.exp (-(g.κ/48*(U/Real.exp y))) ≤ E →
          let S := d.room.self_of_nhds.safe (level s N θ i)
          Bound ((twins W (testing U b)).restrict (S ×ˢ S)) 128
            (fun z => d.focusCorrection hi X b z.1 z.2 (Real.exp y) U E g)
            (focusVariation g A f*(2*B₀)) := by
  intro f
  filter_upwards [earlier_drift_boundary_height W φ m B family g.hκ M,
    earlier_drift_residual W φ m B M K₂ θ Z n g hZ,
    eventually_ge_atTop (10:ℝ)] with N h₁ h₂ h₃
  intro A C y J s w d k hk hr hplate hv hres hl hu hs X e g₀ t H hX hσ a i he B₀
  obtain ⟨hfee,Y,hY,hy⟩ := h₂ d hk hr hres hl hu hs X e t
  have hH := hX.nn
  have hH' : 0 ≤ B₀ := (d.charge_nn hk.le X).trans (d.charge_le_paperMajor hk.le X hH)
  have hi : i ≤ k := candidate_le _
  have hA := h₃.trans d.fit.low
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (d.fit.positive.le.trans d.fit.low)
  obtain ⟨ha,hb,_⟩ := candidate_range d.fit hr hk hA hl hu hs a
  have hc : Real.exp y / Tangent.Radii.radius N A θ i ≤ A^f := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (Nat.floor_le s.pos.le) f)
    rw [div_le_iff₀ (d.fit.pos he),mul_comm]
    exact (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hn) f)).mp ha
  have ht := le_mul_of_one_le_left hH (Real.one_le_exp_iff.mpr
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 13) s.pos.le))
  have hY₀ : 1 ≤ A^f := one_le_pow₀ (d.fit.positive.le.trans d.fit.low)
  have hB := hfee a
  dsimp only at hB
  rw [d.point_time e] at hB
  constructor
  · intro x
    have hp := t.panel a
    have hr₀ := s.pos
    have hpr := earlier_pair_rms hp.joint (fun u => hp.read_height u hk.le hH hY₀ hl hc)
      (x,x) (by positivity : 0 < A^3*Real.exp y) g.hκ
    refine earlier_focus_fund (n:=f) hp g (Real.exp_pos _) hH' hB hpr hY ?_
    filter_upwards [hy] with z hz
    have hh := hz a
    dsimp only at hh
    rw [d.point_time e] at hh
    exact hh
  intro b U E hU hE
  have hm := (one_le_div (Real.exp_pos _)).mpr hU
  have hμ := (div_mul_cancel₀ U (Real.exp_pos y).ne').le
  have hw₀ := h₁ d hr hplate hv X hX.global (hσ.trans ht)
    hk hi hZ hY₀ hl hc hb (b,b) hm hμ
  exact earlier_focus_correction (n:=f) (hi:=he) (X:=X) (d:=d)
    g (Real.exp_pos _) hH' ((Real.exp_pos _).le.trans hU) hE hB hw₀

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialFocus6Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {V : Input} {γ η Z E K' : ℝ} {e}
variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}
variable {hk : k < endIndex} {ν P₀ : ℝ}

theorem trial_earlier_focus_cover (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (family : Alarm.Family m)
    (hh : 103 < m.H) (B M K₂ θ Z : ℝ) (n : ℕ) (a g : EarlierDrift)
    (hZ : 30 ≤ Z) (hδ : 0 < δ) (hδ₀ : 0 < δ₀) :
    let f := largePower θ (chosenPower Z) (2*n)
    ∀ᶠ N in atTop, ∀ {A C y J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → w ∈ Plate β J A → -w.1 = A → Trajectory.Body.Safe β (2*J) A w.2.1 →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
      ∀ (X : TangentV) (e : s.Shot y) {g₀ : TrueRule q} (_t : d.TrueTable hk e X Z n g₀ K₂) {H : ℝ},
      forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≠ 0 →
      TrialBudget s w (Tangent.Radii.radius N A θ 0) X H →
      ∀ (x b : UnitTorus) {U E : ℝ}, Real.exp y ≤ U → Real.exp (-A) ≤ E →
        Real.exp (-(g.κ/48*(U/Real.exp y))) ≤ E →
        d.FocusUniform y hk X Z n x b U δ₀ δ (Room.focusedExponent m) E a g
          (focusedCoverPrice a g A n f (d.paperMajor X H k) H K₂
            (scaling w A (Tangent.Radii.radius N A θ 0) X)) := by
  intro f
  let ξ₀ := Room.focusedExponent m
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((Room.RawMotion.window_response W φ m B).and
    ((focus_tail_rates q ξ₀ hδ₀).and (focus_tail_rates q ξ₀ (half_pos hδ))))
  filter_upwards [trial_earlier_focus_limits W φ m family B M K₂ θ Z n a hZ,
    trial_earlier_focus_limits W φ m family B M K₂ θ Z n g hZ,
    reserve_even (by decide : 0 < 128) W φ m B hh,
    eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius),
    eventually_ge_atTop (10:ℝ),eventually_ge_atTop (4*q.setup.loss.K),
    eventually_ge_atTop (8*((2+1)+B+1)+2)] with N h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  intro A C y J s w d k hk hr hplate hw hx hl hu hs X e g₀ t H hne hX x b U E hU he hE
  have hw' : A/2 ≤ -w.1 := (half_le_self s.pos.le).trans_eq hw.symm
  have hv : ‖w.2.1.2.1‖ ≤ 1 := by
    have hg := nonneg_of_mul_nonneg_left (Real.pi_pos.le.trans hx.strength.1)
      (Real.sqrt_pos.mpr s.pos)
    have hsqrt : 8 ≤ Real.sqrt A := (Real.le_sqrt (by norm_num) s.pos.le).mpr
      (by norm_num; linarith only [s.large])
    rw [Real.norm_of_nonneg hg]
    have hh : w.2.1.2.1 * Real.sqrt A ≤ 8 :=
      hx.strength.2.trans (by linarith only [Real.pi_le_four])
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact hh.trans hsqrt) (Real.sqrt_pos.mpr s.pos)
  have he' : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let r := d.room.self_of_nhds
    have hu' : r.data.i.ε = Real.exp (-(-w.1)) := record_scale r.pos w.2.1
    rw [hu',Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,h₅,hw',Real.add_one_le_exp (-w.1)]
  have hres : d.ThermalReserve 256 := h₃ d hw' hv
  have hσ := hX.scale hne
  have hξ : historyExponent m + 2 + 80 ≤ ξ₀ := by
    unfold ξ₀ Room.focusedExponent
    linarith only [historyExponent_nonneg m]
  have ht : Real.exp (-(6*A)) ≤ s.startTime := by
    rw [←neg_mul]
    exact micro_bottom (by norm_num) (s.start 0).hb (h₈.trans d.fit.low)
      (by rw [record_length]; linarith only [s.pos])
  obtain ⟨ht₁,ht₂,ht₃⟩ := hT A (h₄.trans d.fit.low)
  refine earlier_focus_uniform ((Real.exp_pos _).le.trans he) ?_
  intro j i hi
  have hj : i ≤ k := candidate_le _
  have hor := (d.level_le hk.le hj hr).trans (d.shot_between hk hl hu).2.1
  have ho := ht₁ d.room.self_of_nhds d.room he' (d.motion hi X)
  have hab := h₁ d hk hr hplate hv hres hl hu hs X e t hX hσ j
  have hgb := h₂ d hk hr hplate hv hres hl hu hs X e t hX hσ j
  exact earlier_focus_coupling e t.slender.1 he hor (hab.1 x) (hgb.1 x)
    (d.trial_earlier_focus_tail_window hi X e hr ho hres hX hσ hξ (h₆.trans d.fit.low)
      (h₇.trans d.fit.low) (ht₂ ht))
    (d.trial_earlier_focus_tail_window hi X e hr ho hres hX hσ hξ (h₆.trans d.fit.low)
      (h₇.trans d.fit.low) (ht₃ ht))
    (hgb.2 b hU hE)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialFocus7Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {V : Input} {γ η Z E K' : ℝ} {e}
variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}
variable {hk : k < endIndex} {ν P₀ : ℝ}

theorem trial_earlier_focus_polynomial (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (family : Alarm.Family m)
    (hh : 103 < m.H) (B M K₂ θ Z : ℝ) (n : ℕ) (a g : EarlierDrift)
    (hK : 2 ≤ K₂) (hZ : 30 ≤ Z) (hδ : 0 < δ) (hδ₀ : 0 < δ₀) :
    let f := largePower θ (chosenPower Z) (2*n)
    ∀ᶠ N in atTop, ∀ {A C y J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → w ∈ Plate β J A → -w.1 = A → Trajectory.Body.Safe β (2*J) A w.2.1 →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
      ∀ (X : TangentV) (e : s.Shot y) {g₀ : TrueRule q} (_t : d.TrueTable hk e X Z n g₀ K₂) {H : ℝ},
      forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≠ 0 →
      TrialBudget s w (Tangent.Radii.radius N A θ 0) X H →
      ∀ (x b : UnitTorus) {U E : ℝ}, Real.exp y ≤ U → Real.exp (-A) ≤ E →
        Real.exp (-(g.κ/48*(U/Real.exp y))) ≤ E →
        d.FocusUniform y hk X Z n x b U δ₀ δ (Room.focusedExponent m) E a g
          (focusedPolynomial a g A n f * d.paperMajor X H k) := by
  intro f
  filter_upwards [trial_earlier_focus_cover W φ m family hh B M K₂ θ Z n a g hZ hδ hδ₀,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with N hf hN
  intro A C y J s w d k hk hr hplate hw hx hl hu hs X e g₀ t H hne hX x b U E hU he hE
  have hσ := hX.scale hne
  have hH := hX.nn
  exact (hf d hk hr hplate hw hx hl hu hs X e t hne hX x b hU he hE).mono
    (focused_price_polynomial s.pos.le hH hσ hK (d.floor_le_paperMajor hk.le X hH hN))

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialFocus8Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {V : Input} {γ η Z E K' : ℝ} {e}
variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}

theorem trial_earlier_focus_all_costs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (family : Alarm.Family m)
    (hh : 103 < m.H) (B M θ Z : ℝ) (n : ℕ) (a g : EarlierDrift)
    (hZ : 30 ≤ Z) (hδ : 0 < δ) (hδ₀ : 0 < δ₀) :
    let f := largePower θ (chosenPower Z) (2*n)
    ∀ᶠ N in atTop, ∀ {A C y J : ℝ} {x₀ : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x₀,0) N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
      ∀ (X : TangentV) (_e : s.Shot y) {H : ℝ},
      TrialBudget s (-A,x₀,0) (Tangent.Radii.radius N A θ 0) X H →
      ∀ (x b : UnitTorus) {U E : ℝ}, Real.exp y ≤ U → Real.exp (-A) ≤ E →
        Real.exp (-(g.κ/48*(U/Real.exp y))) ≤ E →
        d.FocusUniform y hk X Z n x b U δ₀ δ (Room.focusedExponent m) E a g
          (focusedPolynomial a g A n f * d.paperMajor X H k) := by
  intro f
  obtain ⟨g₀,h₁⟩ := true_table W φ m B M 2 θ Z n hZ
  obtain ⟨T,hT⟩ := eventually_atTop.1 (Room.RawMotion.window_response W φ m B)
  filter_upwards [h₁,trial_earlier_focus_polynomial W φ m family hh B M 2 θ Z n a g le_rfl hZ hδ hδ₀,
    reserve_even (by decide : 0 < 128) W φ m B hh,
    eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius)] with N h₁ h₂ h₃ h₄ h₅
  intro A C y J x₀ s d k hk hr hx hl hu hs X e H hX x b U E hU he hE
  have hw : A/2 ≤ - -A := (half_le_self s.pos.le).trans_eq (neg_neg A).symm
  have hv : ‖x₀.2.1‖ ≤ 1 := by
    have hg := nonneg_of_mul_nonneg_left (Real.pi_pos.le.trans hx.strength.1)
      (Real.sqrt_pos.mpr s.pos)
    have hsqrt : 8 ≤ Real.sqrt A := (Real.le_sqrt (by norm_num) s.pos.le).mpr
      (by norm_num; linarith only [s.large])
    rw [Real.norm_of_nonneg hg]
    have hh : x₀.2.1 * Real.sqrt A ≤ 8 :=
      hx.strength.2.trans (by linarith only [Real.pi_le_four])
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact hh.trans hsqrt) (Real.sqrt_pos.mpr s.pos)
  by_cases hne : forward (Tangent.Radii.radius N A θ 0) x₀.2.1 X = 0
  · have hε : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
      let r := d.room.self_of_nhds
      have hu' : r.data.i.ε = Real.exp (-(-(-A))) := record_scale r.pos x₀
      rw [hu',Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
      linarith only [d.fit.low,h₅,hw,Real.add_one_le_exp (- -A)]
    have hH := hX.nn
    have hp := (d.charge_nn hk.le X).trans (d.charge_le_paperMajor hk.le X hH)
    refine earlier_focus_idle e hr (fun i hi =>
      hT A (h₄.trans d.fit.low) d.room.self_of_nhds d.room hε (d.motion hi X)) hne ?_
    have ha₁ := radialCost_nn a.hκ
    have ha₂ := radialCost_nn g.hκ
    have ha₃ := radialCost_nn (half_pos g.hκ)
    have := s.pos
    unfold focusedPolynomial focusHeight focusVariation
    positivity
  have hres : d.ThermalReserve 256 := h₃ d hw hv
  obtain ⟨_,⟨t⟩⟩ := h₁ d hk hr hres hl hu hs X
  exact h₂ d hk hr (d.earlier_board_strength hx).1 (neg_neg A) hx hl hu hs X e t hne hX x b hU he hE

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialFocus9Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {V : Input} {γ η Z E K' : ℝ} {e}
variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}
set_option maxHeartbeats 6700000

theorem trial_earlier_focused_conclusion (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : β ≤ 1/100000000) {H₀ : ℝ} (hH₀ : 0 ≤ H₀) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup) {K u : ℝ},
      SensorSetup W φ m B K u → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      ∃ (a g : EarlierDrift) (G L C₀ C₁ : ℝ), 1 ≤ G ∧ 1 ≤ L ∧ 0 < C₀ ∧ 0 < C₁ ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ (n : ℕ) (D₀ χ : ℝ), 1 ≤ D₀ ∧ 0 < χ ∧
      ∀ θ M Z : ℝ, 30 ≤ Z →
      let f := largePower θ (chosenPower Z) (2*n)
      ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
        (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
        Through (s.sample x₀) P (-β*A) (2*R) →
        ∃ D D' : Set (ℕ → Ω),
          MeasurableSet D ∧ (ν₀).real D ≤ 2*Real.exp (-H₀*A) ∧
          MeasurableSet D' ∧ (ν₀).real D' ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
          ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          TrialBudget s (-A,x₀,0) (Tangent.Radii.radius N A θ 0) X H →
          ∀ (b : UnitTorus) {U : ℝ}, D₀*Real.exp y ≤ U → U ≤ A^2*Real.exp y →
          ∀ (p : PT) (x : UnitTorus), x ∈ ({p.1,p.2} : Set UnitTorus) → dist b x ≤ U/960 →
            d.FocusTwins e hk X Z n p x b U (earlierDecayFloor χ A (U/Real.exp y))
              (focusedPolynomial a g A n f * d.paperMajor X H k) G L C₀ C₁ D D' := by
  filter_upwards [earlier_focused_events W φ hβ hH₀,eventually_gt_atTop (0:ℝ)] with B hsel hb
  intro q m K u hs family hh hd
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨D₁,L',κ',γ',α',hD₁,hL',hκ',hγ',hα',hsel⟩ := hsel q m family hh hd
  let g : EarlierDrift := ⟨L',κ',γ',α',hL',hκ',hγ',hα'⟩
  obtain ⟨J₀,C₀,δ₀,L₀,κ₀,γ₀,hJ₀,hC₀,hδ₀,hL₀,hκ₀,hγ₀,ht⟩ :=
    Room.earlier_focused_bulk W φ m B family
  let a : EarlierDrift := ⟨L₀,κ₀,γ₀,1,hL₀,hκ₀,hγ₀,zero_lt_one⟩
  obtain ⟨D₂,K',C',δ,T,γ,hD₂,hK',hC',hδ,hT',hγ,hw⟩ :=
    Room.earlier_focused_columns W φ m B family
  obtain ⟨D₃,G,L,α,hD₃,hG,hL,hα,hp⟩ := hs.earlier_rate_physical hb family hT hh hd hβ
  obtain ⟨A₀,hA₀⟩ := eventually_atTop.1 (ht.and (hw.and (Room.focused_gate_upgrade hs)))
  refine ⟨a,g,G,L,C₀,max C' T,hG,hL,hC₀,hC'.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hp,eventually_gt_atTop (0:ℝ)] with R hp hR
  filter_upwards [hp] with J hp
  obtain ⟨n,hsel⟩ := hsel R J hR
  let D₀ := max D₁ (max D₂ (max D₃ (max (focusDivisor n) (8*(φ.radius+m.d.φ.radius)))))
  let χ := focusExponent γ g.α α δ g.κ n
  have hD₀ : 1 ≤ D₀ := (by linarith only [hD₁] : 1 ≤ D₁).trans (le_max_left _ _)
  refine ⟨n,D₀,χ,hD₀,focus_exponent_pos hγ g.hα hα hδ g.hκ n,?_⟩
  intro θ M Z hZ f
  filter_upwards [hsel θ M Z hZ,hp,
    trial_earlier_focus_all_costs W φ m family hh B M θ Z n a g hZ hδ hδ₀,
    eventually_ge_atTop A₀,eventually_ge_atTop (10:ℝ),eventually_ge_atTop (1/J₀),
    eventually_ge_atTop ((1200:ℝ)^(2*n))] with N hf hp hcost hN hn hj hn'
  intro A C x₀ s d hr hx hrun
  obtain ⟨ht,hw,hg⟩ := hA₀ A (hN.trans d.fit.low)
  obtain ⟨D,hD,hP,hF⟩ := hf d hr hx hrun
  obtain ⟨D',F,hD',hP',hW⟩ := hp d hr hx hrun
  refine ⟨D,D',hD,hP,hD',hP',?_⟩
  intro k hk y hl hu hcut e X H hX b U hU hU₀ p x hxp hbx
  have he := (d.earlier_shot_horizon e hβ hk hl hu).2.2
  have hw₀ := (d.earlier_board_strength hx).1
  have ht₀ := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at ht₀
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht₀
  have heq : Real.sqrt ((Real.exp y)^2) = Real.exp y := Real.sqrt_sq (Real.exp_pos _).le
  have h₀₁ := ((d.fit.site_le hr (Nat.zero_le k) hk.le).trans hl).trans_eq heq.symm
  have h₁ := d.tiny_padding hw₀ he le_rfl h₀₁ ht₀
  rw [heq] at h₁
  have hu₀ {v : ℝ} (h : v ≤ D₀) := (mul_le_mul_of_nonneg_right h (Real.exp_pos y).le).trans hU
  obtain ⟨hd₁,hd₂,hd₃,hd₄,hd₅⟩ :
      D₁ ≤ D₀ ∧ D₂ ≤ D₀ ∧ D₃ ≤ D₀ ∧ focusDivisor n ≤ D₀ ∧ 8*(φ.radius+m.d.φ.radius) ≤ D₀ := by
    have hill : max D₁ (max D₂ (max D₃
      (max (focusDivisor n) (8*(φ.radius+m.d.φ.radius))))) ≤ D₀ := le_rfl
    simp only [max_le_iff] at hill
    exact hill
  have h₃ : 3*(U/4) + m.padding φ d.room.self_of_nhds.data.i s.grid (s.grid.firstFace y) ≤ U := by
    linarith only [h₁,hu₀ hd₅]
  have hA := hn.trans d.fit.low
  have hJ' := (div_le_iff₀' hJ₀).mp ((hj.trans d.fit.low).trans (scale_floor hA).2)
  have hU₁ := ((one_mul (Real.exp y)).symm.le.trans (hu₀ hD₀))
  exact earlier_focus_twins (a:=a) (g:=g) p hxp hA (hn'.trans d.fit.low)
    hu hJ' (d.shot_between hk hl hu).2.2 hU₀ hbx hδ hδ₀ (zero_le_one.trans hG)
    (zero_le_one.trans hL) hγ hα (hu₀ hd₃) (hu₀ hd₄) (hW hk hl hu e) (hg d e)
    (hw d.room.self_of_nhds he (Real.exp_pos y) (by rw [←heq]; exact Real.sqrt_le_sqrt ht₀) (hu₀ hd₂) h₃)
    (ht d.room.self_of_nhds) (hF hk y hl hu hcut e X b (hu₀ hd₁))
    (hcost d hk hr hx hl hu hcut X e hX x b hU₁)

end Board
end Gauge
end Critical.Shield.Method.Vary
end