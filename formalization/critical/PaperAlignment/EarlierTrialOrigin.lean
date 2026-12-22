import Critical.AnnulusBallTrialSize
import PaperAlignment.EarlierTrialBudget

/-! The T:trial matched coordinates have only a polynomial cost in the scaled short-time estimates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialOriginUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} {g₀ : TrueRule q}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}

include d in
theorem trial_budget_from_norm (hw : w ∈ Plate β J A) (hX : A^2*‖X‖ ≤ H₁) :
    TrialBudget s w (r₀) X H₁ := by
  let V := forward (r₀) w.2.1.2.1 X
  have ht := d.origin_lower hw
  have hA := s.pos
  have ha : 1 ≤ A := by linarith only [s.large]
  have hH := (show 0 ≤ A^2*‖X‖ by positivity).trans hX
  have hX' := (le_mul_of_one_le_left (norm_nonneg X) (one_le_pow₀ (n:=2) ha)).trans hX
  have h₁ : (Real.exp A ^ 3)⁻¹ ≤ (r₀) := by
    rw [←Real.exp_nat_mul,←Real.exp_neg]
    push_cast
    exact (Real.exp_le_exp.mpr (by linarith only [d.fit.low])).trans d.fit.origin.1
  have h₂ : (Real.exp A)⁻¹ ≤ w.2.1.2.1 := by
    rw [←Real.exp_neg]
    exact (h₀).annular_coupling ha
  have h₃ : 2 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  have hV : ‖V‖ ≤ Real.exp (6*A)*H₁ := by
    refine (matched_forward h₃ h₁ h₂ X).trans
      ((mul_le_mul_of_nonneg_left hX' (by positivity)).trans_eq ?_)
    rw [←Real.exp_nat_mul]
    norm_num
  constructor
  · exact hV.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hA])) hH)
  · intro hn
    rw [scaling,Shot.factor,if_neg hn,max_le_iff]
    refine ⟨?_,?_⟩
    · rw [←Real.norm_eq_abs]
      exact (norm_fst_le X).trans hX'
    rw [div_le_iff₀ (Real.exp_pos _),mul_comm H₁]
    exact hV.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hA])) hH)
  · let σ := scaling w A (r₀) X
    have hc : 0 < σ := Shot.factor_pos A (r₀) w.2.1.2.1 X
    have hz : σ * shortSize s (-σ⁻¹ • V) = shortSize s V := by
      change σ * (‖(-σ⁻¹) • V.1‖ + s.startTime * ‖(-σ⁻¹) • V.2.1.1‖ +
        ‖(-σ⁻¹) • V.2.1.2.1‖ + ‖(-σ⁻¹) • V.2.1.2.2‖) = _
      simp only [_root_.norm_smul,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
      change _ = ‖V.1‖ + s.startTime*‖V.2.1.1‖+‖V.2.1.2.1‖+‖V.2.1.2.2‖
      field_simp
    exact hz.symm.trans_le ((d.scaled_size ht X).trans (hX.trans (by linarith only [hH])))
  exact (norm_snd_le X.2.2).trans ((norm_snd_le X.2).trans ((norm_snd_le X).trans hX'))

def trialInput (g N : ℝ) (x : TangentV) := Readings.size (g*N^(-1/50:ℝ)) x

include d in
theorem trial_budget_origin (hw : w ∈ Plate β J A) (h : Regime C N θ)
    (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    {a b : ℝ} (ha : |a| ≤ N) (hb : |b| ≤ (2+C)*(w.2.1.2.1^2)^2) (x : TangentV) :
    TrialBudget s w (r₀) (Tangent.Match.trial a b w.2.1.2.1 x)
      (A^6*trialInput w.2.1.2.1 N x) := by
  have ht := d.origin_lower hw
  have hA := s.pos
  have h₁ : 2 ≤ A := by linarith only [s.large]
  have h₂ : 1 ≤ A := by linarith only [h₁]
  have hn := h.ready.large
  have hz : (A^2)⁻¹ ≤ w.2.1.2.1*N^(-1/50:ℝ) := by
    have h₃ : N⁻¹ ≤ N^(-1/50:ℝ) := by
      simpa only [Real.rpow_neg_one] using
        (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (-1:ℝ) ≤ -1/50))
    have h₄ : A⁻¹ ≤ w.2.1.2.1 := by rwa [← one_div,div_le_iff₀' hA]
    rw [←inv_pow,sq]
    exact mul_le_mul h₄ ((inv_anti₀ (zero_lt_one.trans_le hn) d.fit.low).trans h₃)
      (by positivity) hg.le
  have hu : ‖x‖ ≤ A^2 * trialInput w.2.1.2.1 N x := (inv_mul_le_iff₀ (by positivity : 0 < A^2)).mp
    (match_size h₂ hz x)
  have hgu : w.2.1.2.1 ≤ 1 := (h.weak hg hq).trans
    (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num))
  have hb' : |b| ≤ A := by
    have h₃ : N^θ ≤ N := by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn (by linarith only [h.short] : θ ≤ 1)
    have h₄ : 2+C ≤ N := by linarith only [h.constant,h.low,h₃]
    exact hb.trans ((mul_le_mul h₄ (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hg.le hgu))
      (sq_nonneg _) (zero_le_one.trans hn)).trans ((mul_one _).le.trans d.fit.low))
  have he := matched_trial h₁ (ha.trans d.fit.low) hb' ((abs_of_pos hg).le.trans (hgu.trans h₂)) x
  exact d.trial_budget_from_norm hw ((mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg A))) (sq_nonneg A)).trans_eq (by ring))

theorem trial_major_reduce (hk : k ≤ endIndex) (X : TangentV) (H : ℝ) :
    d.paperMajor X (A^6*H) k ≤ A^6*d.paperMajor X H k := by
  let Y := d.paperHeight X 0
  have hA := d.fit.positive.le.trans d.fit.low
  have hY : 0 ≤ Y := by
    have hu := d.paperHeight_le (Nat.zero_le _) X 0
    rw [div_self (d.fit.pos (Nat.zero_le _)).ne',Real.one_rpow,one_mul,zero_add] at hu
    exact (d.charge_nn _ _).trans hu
  have ht (h : ℝ) : d.paperHeight X h = h+Y := by simp [Y,paperHeight]
  have h₀' : 0 ≤ ((r₀) / rad k)^(1/4:ℝ) :=
    Real.rpow_nonneg (div_nonneg (d.fit.pos (Nat.zero_le _)).le (d.fit.pos hk).le) _
  unfold paperMajor
  rw [ht,ht H,mul_left_comm (A^6),mul_add (A^6) H Y]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (le_mul_of_one_le_left hY (one_le_pow₀ hA))) h₀'

theorem trial_reduce {e : s.Shot y} (hk : k ≤ endIndex) {a : ℕ} {τ : ℝ}
    (hH : 0 ≤ H₁)
    (h : d.JumpPaper e X k a (A^6*H₁) (K₀+6) τ ∧ d.JumpRare e X k (a+1) (A^6*H₁)) :
    d.JumpPaper e X k (a+6) H₁ K₀ τ ∧ d.JumpRare e X k (a+6+1) H₁ := by
  have hA := s.pos
  have hm := trial_major_reduce (d:=d) hk X H₁
  have hQ := (d.charge_nn hk X).trans (d.charge_le_paperMajor hk X hH)
  have he : Real.exp (-(K₀+6+2)*A)*(A^6*H₁) ≤ Real.exp (-(K₀+2)*A)*H₁ := by
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ s.pos.le (show A ≤ Real.exp A by linarith only [Real.add_one_le_exp A]) 6)
      (Real.exp_pos _).le).trans_eq ?_) hH
    rw [←Real.exp_nat_mul,←Real.exp_add]
    push_cast
    congr 1
    ring
  constructor
  · intro l hl hl' hl₀ p V u hu S
    obtain ⟨h₁,h₂⟩ := h.1 hl hl' hl₀ p u hu
    have hh := add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm (Real.exp_pos (-(τ*u))).le) (pow_nonneg s.pos.le a)) he
    rw [mul_left_comm (Real.exp (-(τ*u))) (A^6),←mul_assoc (A^a) (A^6),←pow_add] at hh
    exact ⟨fun hd => (h₁ hd).mono hh,fun U hU => (h₂ U hU).mono hh⟩
  intro l hl hl' hl₀ p V
  have hh := mul_le_mul_of_nonneg_left hm (pow_nonneg s.pos.le (a+1))
  rw [←mul_assoc,←pow_add,show a+1+6=a+6+1 by omega] at hh
  have h₁ := (h.2 hl hl' hl₀ p).1.mono hh
  exact ⟨h₁,fun v o {ι} I S hI he => jump_rare_input hA hQ h₁ I S hI he⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end