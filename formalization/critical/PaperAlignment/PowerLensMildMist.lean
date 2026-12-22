import PaperAlignment.PowerLensMildQuote
import PaperAlignment.EarlierTrialFocus
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildMistOpearlierFocusedMistUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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

variable {τ : ℝ} (hτ : 0 < τ) (huτ : τ ≤ 1/100)
theorem mild_operator_estimate {hi : i ≤ endIndex} {e : s.Shot y} {X : TangentV}
    (hl : (ind i) ≤ s.grid.firstFace y)
    (hf : d.room.self_of_nhds.Follows z (passing w A (r₀) X)
      (d.state hi X z) (ind i) (s.grid.firstFace y))
    (h : ∀ j ≤ s.grid.firstFace y, scaling w A (r₀) X * ‖d.state hi X z j‖ ≤ Z) :
    d.mildMist hτ huτ y hi X z ≤ (2*Real.exp (-(lensDecay q hτ huτ/2*(A^2/10))))*Z := by
  have he : d.state hi X z (s.grid.firstFace y) - d.state hi X z (ind i) = d.changeSum y hi X z :=
    d.room.self_of_nhds.charges z (passing w A (r₀) X) _ hf hl le_rfl
  have hσ : 0 < scaling w A (r₀) X := Shot.factor_pos A (r₀) w.2.1.2.1 X
  rw [mildMist,jumpOperator,←he,←Complex.coe_smul,norm_smul,Complex.norm_real,norm_neg,Real.norm_of_nonneg hσ.le]
  have h₁ := mul_le_mul_of_nonneg_left (norm_sub_le (d.state hi X z (s.grid.firstFace y))
    (d.state hi X z (ind i))) hσ.le
  rw [mul_add] at h₁
  exact (mul_le_mul_of_nonneg_right (h₁.trans (add_le_add (h _ le_rfl) (h _ hl)))
    (Real.exp_pos _).le).trans_eq (by ring)

theorem mild_mist_idle (d : Board s w N θ M) (hi : i ≤ endIndex)
    (X : TangentV) (e : s.Shot y) (hr : Regime C N θ)
    (ho : Room.WindowResponse d.room.self_of_nhds (d.motion hi X).response (d.motion hi X).off)
    (hl : (ind i) ≤ s.grid.firstFace y)
    (hv : forward (r₀) w.2.1.2.1 X = 0) :
    ∀ᵐ z ∂ν₀, z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) → d.mildMist hτ huτ y hi X z ≤ 0 := by
  have hh (j : ℕ) (hj : j ≤ s.grid.firstFace y) :
      ∀ᵐ z ∂ν₀, z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
        scaling w A (r₀) X * ‖d.state hi X z j‖ ≤ 0 := by
    have hu := hj.trans e.bound
    obtain ⟨Y,hY,he⟩ := d.idle_charge hv hi j hu
    have he₀ := hY.upper
    rw [ENNReal.ofReal_zero,nonpos_iff_eq_zero] at he₀
    have hZ := (eLpNorm_eq_zero_iff hY.measured (by norm_num : (256:ℝ≥0∞) ≠ 0)).mp (by
      simpa only [Nat.cast_ofNat] using he₀)
    filter_upwards [he,hZ,(ae_restrict_iff' (d.room.self_of_nhds.safe_meas hu)).mp
      (d.state_scale (X:=X) hi hu)] with z h₁ h₂ h₃ hz
    have hs : z ∈ d.room.self_of_nhds.safe j := by
      intro h
      rcases h with h | h
      · exact hz (Or.inl h)
      obtain ⟨l,hl,hv⟩ := mem_iUnion₂.mp h
      exact hz (Or.inr (mem_iUnion₂.mpr ⟨l,Finset.mem_range.mpr ((Finset.mem_range.mp hl).trans_le hj),hv⟩))
    rw [h₃ hs,hv,map_zero,zero_sub,norm_neg]
    exact h₁.trans_eq h₂
  filter_upwards [(ae_restrict_iff' (d.room.self_of_nhds.safe_meas e.bound)).mp
    (d.point_follows e hi hr ho),ae_all_iff.mpr (fun j => ae_all_iff.mpr (hh j))]
    with z hp h hz
  simpa only [mul_zero] using mild_operator_estimate hτ huτ (e:=e) hl (hp hz) (fun j hj => h j hj hz)


end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildMistOneiEarlierTrialFocus3Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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

variable {τ : ℝ} (hτ : 0 < τ) (huτ : τ ≤ 1/100)
theorem mild_mist_one (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (e : s.Shot y) (hr : Regime C N θ)
    (ho : Room.WindowResponse d.room.self_of_nhds (d.motion hi X).response (d.motion hi X).off)
    (hl : (ind i) ≤ s.grid.firstFace y)
    (h : d.ThermalReserve 256) {H₁ : ℝ} (hv : TrialBudget s w (r₀) X H₁)
    (hA : 10 ≤ A) (hn : 4*q.setup.loss.K ≤ A)
    (hδ : 20*(historyExponent m+82)/lensDecay q hτ huτ ≤ A) :
    ∃ U : (ℕ → Ω) → ℝ, Bound ν₀ 128 U (Real.exp (-2*A)*H₁) ∧
      ∀ᵐ z ∂ν₀, z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) → d.mildMist hτ huτ y hi X z ≤ U z := by
  have hH := hv.nn
  by_cases hv' : forward (r₀) w.2.1.2.1 X = 0
  · exact ⟨_,(Bound.zero (H:=ℝ)).mono (by positivity),d.mild_mist_idle hτ huτ hi X e hr ho hl hv'⟩
  let ξ := historyExponent m + 82
  let t := 2*Real.exp (-(lensDecay q hτ huτ/2*(A^2/10)))
  have ht' : 0 ≤ t := by unfold t; positivity
  have hξ : historyExponent m + 2 + 80 ≤ ξ := by unfold ξ;linarith only []
  have ht : t ≤ 3*Real.exp ((13-ξ)*A) := by
    have hδ₀ : 0 < lensDecay q hτ huτ := (Room.lens_compact_pulse q hτ huτ).choose_spec.choose_spec.2.1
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
  exact mild_operator_estimate hτ huτ (e:=e) hl (hf hz) hs₀

end Board
end Gauge
end Critical.Shield.Method.Vary
end


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildMistAlliEarlierTrialFocus4Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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

variable {τ : ℝ} (hτ : 0 < τ) (huτ : τ ≤ 1/100)
def MildMistPaid (d : Board s w N θ M) (y : ℝ) (hk : k < endIndex)
    (X : TangentV) (ν : ℝ) (n : ℕ) (Z : ℝ) :=
  ∃ V : (ℕ → Ω) → ℝ, Bound ν₀ 128 V (((2*(2*n)+1:ℕ):ℝ)*Z) ∧
    ∀ᵐ z ∂ν₀, z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    ∀ j : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower ν) k j
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower ν) (θ := θ) (k := k) j.val).trans hk.le
      d.mildMist hτ huτ y hi X z ≤ ‖V z‖ * Real.exp (-A)

theorem mild_mist_all (d : Board s w N θ M) (hk : k < endIndex)
    (X : TangentV) (e : s.Shot y) (hr : Regime C N θ)
    (ho : ∀ i, ∀ hi : i ≤ endIndex, Room.WindowResponse d.room.self_of_nhds
      (d.motion hi X).response (d.motion hi X).off)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (h : d.ThermalReserve 256) {H₁ : ℝ} (hv : TrialBudget s w (r₀) X H₁)
    (hA : 10 ≤ A) (hn : 4*q.setup.loss.K ≤ A) (hN : 100 ≤ Real.log N)
    (hδ : 20*(historyExponent m+82)/lensDecay q hτ huτ ≤ A) :
    d.MildMistPaid hτ huτ y hk X ν n (d.paperMajor X H₁ k) := by
  let I := Fin (2*(2*n)+1)
  have hi (j : I) : candidate θ (chosenPower ν) k j ≤ endIndex :=
    (candidate_le (p := chosenPower ν) (θ := θ) (k := k) j.val).trans hk.le
  have hh (j : I) := d.mild_mist_one hτ huτ (hi j) X e hr (ho _ (hi j))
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

theorem mild_mist_physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hh : 103 < m.H)
    (B M θ ν : ℝ) (n : ℕ) :
    ∀ᶠ N in atTop, ∀ {A C y J : ℝ} {x₀ : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x₀,0) N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      ∀ (X : TangentV) (_e : s.Shot y) {H : ℝ},
      TrialBudget s (-A,x₀,0) (Tangent.Radii.radius N A θ 0) X H →
      d.MildMistPaid hτ huτ y hk X ν n (d.paperMajor X H k) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (Room.RawMotion.window_response W φ m B)
  filter_upwards [reserve_even (by decide : 0 < 128) W φ m B hh,
    eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius),eventually_ge_atTop (10:ℝ),
    eventually_ge_atTop (4*q.setup.loss.K),Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ)),
    eventually_ge_atTop (20*(historyExponent m+82)/lensDecay q hτ huτ)] with N h₃ h₄ h₅ h₆ h₇ h₈ h₉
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
  exact d.mild_mist_all hτ huτ hk X e hr (fun i hi =>
    hT A (h₄.trans d.fit.low) d.room.self_of_nhds d.room hε (d.motion hi X)) hl hu
    (h₃ d hw hv) hX (h₆.trans d.fit.low) (h₇.trans d.fit.low) h₈ (h₉.trans d.fit.low)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

