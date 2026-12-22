import PaperAlignment.EarlierStripTwins
import PaperAlignment.EarlierBriefDrift

/-! Three explicit deterministic envelopes in a local comparison. Only the third coefficient acts on the difference of the two boundary tensors. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefDualUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {δ : ℝ} {hd : 0 < δ} {g : EarlierDrift}

def BriefDualAt (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (hd : 0 < δ)
    (X : TangentV) (g : EarlierDrift) (n : ℕ) (p : PT) (R : ℝ)
    (z z' : ℕ → Ω) (E : ℝ) :=
  let τ := s.scheduled d.fit d.small hi
  let r := Real.exp y
  let D := ((stripPulse g.hκ*g.L)^2 * A^(n*7+6))/r^8
  let U := Real.exp (-(g.α*(R/r)))
  let F := fun (v : ℕ → Ω) (u : PT) => d.shortRowEntry hd hi X τ.bound τ.arc u v
  let W := fun (K : PT → ℂ) (V : PT → ℂ) => ∫ u, K u * V u ∂ν₂
  ∃ K₁ K₂ K₃ : PT → ℂ,
    StripKernel p r g.κ (D*U) K₁ ∧ StripKernel p r g.κ (D*U) K₂ ∧ StripKernel p r g.κ D K₃ ∧
    ‖d.shortPointOld e hd hi X z p-d.shortPointOld e hd hi X z' p -
      (W K₁ (F z)+W K₂ (F z)+W K₃ (F z-F z'))‖ ≤ E

variable {d} in
theorem brief_dual_report {hi : i ≤ endIndex} {e : s.Shot y} {g : EarlierDrift}
    {z z' : ℕ → Ω} {p : PT} {R : ℝ} (hR : 0 ≤ R)
    (hu : Alarm.Thermal.Slender y) (hd' : δ ≤ 1/32)
    (hl : (ind i) ≤ s.grid.firstFace y)
    (h : ∀ u ∈ ({p.1,p.2} : Set UnitTorus),
      g.briefColumns hd d.room.self_of_nhds hl e.bound
        (s.scheduled d.fit d.small hi).arc e.arc R u z z')
    (hb' : (d.site hi).S ≤ δ*(d.point e).S)
    (hn : (d.point e).S/(d.site hi).S ≤ A^n)
    (X : TangentV) {Y Y' : ℝ} :
    let b := d.site hi
    let a := d.point e
    let T := d.current hi hi X
    let L := pulseLoss a.S b.S (g.L*A^2) A g.γ
    L*(b.S*‖T z‖) ≤ Y → L*(b.S*‖T z'‖) ≤ Y' →
    d.BriefDualAt hi e hd X g n p R z z' (3*Y+Y') := by
  intro b a T L hY hY'
  have ha := a.positive
  have hb := b.positive
  have hα := g.hα
  have hr := Real.exp_pos y
  have hbr : b.S ≤ (Real.exp y)^2 := by
    rw [←d.point_time e]
    exact hb'.trans (mul_le_of_le_one_left ha.le (hd'.trans (by norm_num)))
  have he : Real.exp (-(g.α*(R/Real.exp y))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  obtain ⟨K₁,K₂,K₃,hK₁,hK₂,hK₃,hK⟩ :=
    strip_scaled_dual (p:=p) s.pos hr (d.point_time e) hb (sq_nonneg _) (Shot.Tariff.right b)
      hn hbr hu.1 g.hκ hd hd' g.hL (Real.exp_pos _).le he g.hγ
      (h p.1 (by simp)).2.1 (h p.2 (by simp)).1 (h p.2 (by simp)).2.1
      (h p.1 (by simp)).2.2 (h p.2 (by simp)).2.2
  refine ⟨K₁,K₂,K₃,hK₁,hK₂,hK₃,?_⟩
  let τ := s.scheduled d.fit d.small hi
  have hv (v : ℕ → Ω) (u : PT) :
      d.shortRowEntry hd hi X τ.bound τ.arc u v = Reading.shortReport hb hd (T v) u :=
    d.strip_row hi X v hd u
  have hv' (u : PT) :
      Reading.shortReport hb hd (T z) u - Reading.shortReport hb hd (T z') u =
        Reading.shortReport hb hd (T z-T z') u := by
    simp only [Reading.shortReport,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
      inner_sub_right,mul_sub]
  dsimp only [Pi.sub_apply]
  simp_rw [hv,hv']
  rw [d.brief_old_pair,d.brief_old_pair]
  have hL : 0 ≤ L := by unfold L pulseLoss; positivity
  have hT : L*(b.S*‖T z-T z'‖) ≤ Y+Y' := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hb.le) hL).trans ?_
    rw [mul_add,mul_add]
    exact add_le_add hY hY'
  refine (hK (T z) (T z')).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left hY (by norm_num : (0:ℝ) ≤ 2)) hT).trans_eq (by ring)




end Board
end Gauge
end Critical.Shield.Method.Vary
end

/-! An error bound at all candidate boundaries, before coupling the samples. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefDualRateUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 4400000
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


variable {K₂ Z y : ℝ} {hk : k < endIndex}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

open Tangent.Match
theorem brief_dual_rate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M K₂ θ Z : ℝ)
    (n : ℕ) (hZ : 30 ≤ Z) (g : EarlierDrift) :
    ∀ᶠ N in atTop, ∀ {A C y : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → d.ThermalReserve 256 →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      (⌊A⌋₊:ℝ)^(largePower θ (chosenPower Z) (2*n)+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
      ∀ (X : TangentV) {H : ℝ}, TrialBudget s w (Tangent.Radii.radius N A θ 0) X (A^6*H) →
      ∀ (e : s.Shot y), Alarm.Thermal.Slender y →
      ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ 256 Y (Real.exp (-K₂*A)*H) ∧ ∀ᵐ z ∂ν₀,
        ∀ a : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k a
        let hi : i ≤ Tangent.Radii.count N A θ := (candidate_le _).trans hk.le
        let b := d.site hi
        let T := d.current hi hi X z
        pulseLoss (d.point e).S b.S (g.L*A^2) A g.γ*(b.S*‖T‖) ≤ Y z := by
  let f := largePower θ (chosenPower Z) (2*n)*2
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((true_rates f g.hκ g.hγ g.L (historyExponent m) (K₂+6+1)).and
      (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4/β^2))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (10:ℝ),
    eventually_ge_atTop ((2*(2*n)+1:ℕ):ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100*Real.log 2))]
    with N hn hn' hcount hN A C y s w d k hk hr hres hl hu hs X H hX e t
  have ha := hn'.trans d.fit.low
  obtain ⟨hc,hf⟩ := hT A (hn.trans d.fit.low)
  let I := Fin (2*(2*n)+1)
  let i (a : I) := candidate θ (chosenPower Z) k a
  have hi (a : I) : i a < Tangent.Radii.count N A θ := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans_lt hk
  let b (a : I) := d.site (hi a).le
  let L (a : I) := pulseLoss (d.point e).S (b a).S (g.L*A^2) A g.γ
  have hL (a : I) : 0 ≤ L a := by
    have := (d.point e).positive
    have hb := (b a).positive
    unfold L pulseLoss
    positivity
  have ht (a : I) := candidate_range d.fit hr hk ha hl hu hs a
  have hq (a : I) := d.point_ratios (hi a).le e ha hZ (ht a).1 (ht a).2.1
  have ha' : (d.point e).S ≤ 1 := by
    rw [d.point_time]
    exact pow_le_one₀ (Real.exp_pos _).le t.1
  choose U hU hU' using fun a : I => d.operator_envelope hres (by decide) (hi a).le X hf
  have hY (a : I) : Bound ν₀ 256 (fun z => L a * ‖U a z‖) (Real.exp (-(K₂+6+1)*A)) := by
    refine ((hU a).norm.scale (L a)).mono ?_
    rw [Real.norm_of_nonneg (hL a)]
    exact (hc (d.point_time e) ha' (d.restart_floor (hi a).le hN) (hq a).2).2
  obtain ⟨Y,hY',hY''⟩ := pack_errors (hcount.trans d.fit.low) hY
  refine ⟨_,(hY'.norm.scale (A^6*H)).mono (strip_scale s.pos hX.nn),?_⟩
  have hz₀ (a : I) : ∀ᵐ z ∂ν₀, forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0 →
      d.current (hi a).le (hi a).le X z = 0 := by
    by_cases hv : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
    · filter_upwards [d.prior_idle (hi a).le (hi a).le hv] with z h _
      exact h
    exact .of_forall fun _ h => (hv h).elim
  filter_upwards [ae_all_iff.mpr hU',ae_all_iff.mpr hz₀] with z hz hz₀' a j hj b₀ T₀
  have hσ := (Shot.factor_pos A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X).le
  by_cases hv : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
  · unfold T₀
    rw [hz₀' a hv,norm_zero,mul_zero,mul_zero]
    exact mul_nonneg hX.nn (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left (hz a) (hL a)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left ((hY'' z a).trans (le_abs_self _)) hσ).trans
    (mul_le_mul_of_nonneg_right (hX.scale hv) (abs_nonneg (Y z)))


end Board
end Gauge
end Critical.Shield.Method.Vary
end

/-! The selected index is the same in both integral formulae and in the two-sample coefficient comparison. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefDualPointUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 4400000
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


variable {K₂ Z y : ℝ} {hk : k < endIndex}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

open Tangent.Match
open Alarm.OffBall Alarm.OffBall.Collar

theorem brief_twin_residue (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {A H K₂ : ℝ} (hA : 10 ≤ A) {Y : (ℕ → Ω) → ℝ}
    (hY : Bound ν₀ 256 Y (Real.exp (-(K₂+1)*A)*H)) (x : UnitTorus) (U : ℝ) :
    Bound (twins W (testing U x)) 256 (fun z => 3*Y z.1 + Y z.2)
      (Real.exp (-K₂*A)*H) := by
  let hinfo := (OffBall.rawInfo W (testing U x)).le
  have h₁ := (hY.lift _ (Twin.first ν₀ hinfo)).scale 3
  have h₂ := hY.lift _ (Twin.second ν₀ hinfo)
  have he := h₁.add h₂ (by decide)
  rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3)] at he
  refine he.mono ?_
  have hH := nonneg_of_mul_nonneg_right hY.pos (Real.exp_pos _)
  rw [←mul_assoc,←add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hH
  rw [show 3*Real.exp (-(K₂+1)*A)+Real.exp (-(K₂+1)*A) = 4*Real.exp (-(K₂+1)*A) by ring]
  refine (mul_le_mul_of_nonneg_right (show 4 ≤ Real.exp A by linarith only [hA,Real.add_one_le_exp A])
    (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add]
  congr 1
  ring

def BriefTwinPoint (D : Set (ℕ → Ω)) {δ : ℝ} {hd : 0 < δ}
    (b : BriefFullRule q hd) (g : EarlierDrift) (L : ℝ)
    (hk : k < endIndex) (d : Board s w N θ M)
    (e : s.Shot y) (X : TangentV) (Z : ℝ) (n : ℕ) (E Y : (ℕ → Ω) → ℝ) : Prop :=
  ∀ (x : UnitTorus) (R U : ℝ), L*Real.exp y ≤ R →
    R + m.padding φ d.room.self_of_nhds.data.i s.grid (s.grid.firstFace y) ≤ U →
    ∀ᵐ w' ∂twins W (testing U x), w'.1 ∈ d.good → w'.2 ∈ d.good → w'.1 ∉ D → w'.2 ∉ D →
    ∀ p : PT, dist x p.1 ≤ R/240 → dist x p.2 ≤ R/240 →
    ∃ a : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k a
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
      let f := largePower θ (chosenPower Z) (2*n)
      Real.exp y/(n₀)^f ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
      d.BriefDualAt hi e hd X g (f*2) p R w'.1 w'.2 (3*Y w'.1+Y w'.2) ∧
      ∀ v, v = w'.1 ∨ v = w'.2 →
        (d.BriefCutAt hi e X b.single f p v (E v)) ∧
        (∀ x, d.ChangeCells i hi X y n x v) ∧
        (∀ l : ℕ, i ≤ l → ∀ hl : l ≤ endIndex,
          d.shortRowEntry hd hl X e.bound e.arc p v =
          d.shortPointOld e hd hi X v p - Reading.shortJump (d.point e) hd v
            (-(scaling w A (r₀) X) • d.changeSum y hi X v) p +
            ∑ j ∈ Finset.Ico i l, Reading.shortReport (d.point e).positive hd (d.pointMotion e j X v) p)

variable {d} in
theorem brief_twin_point {D : Set (ℕ → Ω)} {δ : ℝ} {hd : 0 < δ}
    {b : BriefFullRule q hd} {g : EarlierDrift} {L : ℝ}
    {hk : k < endIndex} {e : s.Shot y} {X : TangentV} {Z : ℝ} {n : ℕ} {E Y : (ℕ → Ω) → ℝ}
    {g₀ : TrueRule q} {K₂ : ℝ}
    (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂)
    (hd' : δ ≤ 1/100) (hdA : 1/δ+1 ≤ A)
    (hr : Regime C N θ) (hA : 10 ≤ A) (hZ : 30 ≤ Z)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (hcut : BriefCutPoint D b hk d e X Z n E)
    (hY : ∀ᵐ z ∂ν₀, ∀ a : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k a
        let hi : i ≤ endIndex := (candidate_le _).trans hk.le
        let b := d.site hi
        let T := d.current hi hi X z
        pulseLoss (d.point e).S b.S (g.L*A^2) A g.γ*(b.S*‖T‖) ≤ Y z)
    (hL : 1 ≤ L)
    (hraw : ∀ {x : UnitTorus} {R U : ℝ}, L*Real.exp y ≤ R →
        R + m.padding φ d.room.self_of_nhds.data.i s.grid (s.grid.firstFace y) ≤ U →
        ∀ᵐ p ∂twins W (testing U x),
          g.briefTest hd d.room.self_of_nhds e.bound e.arc R x p.1 p.2) :
    BriefTwinPoint D b g L hk d e X Z n E Y := by
  obtain ⟨P₀,hp,h⟩ := hcut
  intro x R U hR hU
  have hr₀ := (mul_pos (zero_lt_one.trans_le hL) (Real.exp_pos _)).le.trans hR
  let hinfo := (OffBall.rawInfo W (testing U x)).le
  filter_upwards [(Twin.first ν₀ hinfo).quasiMeasurePreserving.ae (hp.and hY),
    (Twin.second ν₀ hinfo).quasiMeasurePreserving.ae (hp.and hY), hraw hR hU]
    with z h₁ h₂ h₃ hz hz' hD hD' p hx hx'
  obtain ⟨a,hal,hau,_,hv⟩ := h z.1 z.2 h₁.1 h₂.1 hz hz' hD hD' p
  let i := candidate θ (chosenPower Z) k a
  have hi : i ≤ k := candidate_le _
  have hi' := hi.trans_lt hk
  have hb := d.brief_scale_separation hi'.le e hA hZ hd hdA hau
  have hn := d.point_ratios hi'.le e hA hZ hal hau
  obtain ⟨hl',hh⟩ := (brief_drift_symmetry b t hdA hr hA hZ hl hu a (p:=p) hal hau
    (fun v hw => (hv v hw).2.2.1) x R hr₀ h₃).2 hx hx'
  exact ⟨a,hal,hau,brief_dual_report (d:=d) (hi:=hi'.le) (e:=e) (g:=g) (p:=p)
    hr₀ t.slender (hd'.trans (by norm_num)) hl' hh hb hn.2 X (h₁.2 a) (h₂.2 a),
    fun v hw => ⟨(hv v hw).1,(hv v hw).2.1,(hv v hw).2.2.2⟩⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
end
