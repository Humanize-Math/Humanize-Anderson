import Critical.TransitBoardJumpRead
import Critical.TransitBoardJumpCap
import Critical.TransitBoardJumpEighth
import Critical.TransitBoardJumpSafety

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance jumpRawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}





open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
open Tangent.Match Cubic.Warm Alarm.OffBall Room Even


/-- The terminal switch on either side of every final insertion uses one common earlier noise direction. -/
theorem SensorSetup.raw_switches {u : ℝ} (h : SensorSetup W φ m B K u)
    (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ S in atTop, ∀ᶠ A in atTop, SwitchAt W φ m B J R θ S A := by
  have hc₀ : Alarm.OffBall.Clipping W φ (cloudRate m+10) B := by
    obtain ⟨T,ht⟩ := h.deep
    refine ⟨max T 0, fun i hT hi => ?_⟩
    refine (ht i ((le_max_left _ _).trans hT) hi).trans (Real.exp_le_exp.mpr ?_)
    apply mul_le_mul_of_nonneg_right _ ((le_max_right _ _).trans hT)
    unfold cloudRate
    linarith only [crudePrice_history m,historyExponent_nonneg m]
  have h₈ := FlatBoard.end_grid_eighth W φ m hB family hc₀ hT hh hδ hβ hg hwidth h.localized hd

  have hdiv := tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)
  have hexc := full_exclusion family hh hB hδ hβ hT hsc
  have hroll := h.roll_price hsc hB family hnorm hT hh hδ hβ hg hd
  filter_upwards [hexc,hdiv.eventually h₈,hdiv.eventually hroll] with R hex he hm
  filter_upwards [hex,hdiv.eventually he,hdiv.eventually hm] with J hex he hm
  obtain ⟨d₂,_,he⟩ := he
  let d₁ := ⌈max d₂ 33⌉₊
  have hd₁ : d₂ ≤ (d₁:ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hd₃ : 33 ≤ (d₁:ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  obtain ⟨T,ht⟩ := h.half
  intro θ hθ hθ'
  filter_upwards with S
  filter_upwards [hex,he (D:=d₁) hd₁ 1,hm d₁ zero_lt_one,
    FlatBoard.terminal_size W φ m B hnorm (by linarith only [hh]),
    FlatBoard.end_caps W φ m B hnorm (by linarith only [hh]),
    FlatBoard.ready_depths d₁ 0 zero_lt_one,
    (Real.tendsto_log_atTop.const_mul_atTop hθ).eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 10),
    eventually_ge_atTop |S|,eventually_ge_atTop T,eventually_ge_atTop |q.setup.loss.K|,
    eventually_ge_atTop (200:ℝ)] with A hex he hm hsize hcap hready htheta hlog hS hT hK hA
  intro s x h₀ b hx hr hc hq hx' X H hH hv hf hprice j hj₀ hj ht'
  have h₁ : 1 ≤ A := by linarith only [hA]
  have h₀' : Trajectory.Body.Safe β (2*(J/2)) A x := by rwa [show 2*(J/2) = J by ring]
  have hr' : Through (s.sample x) P (-β*A) (2*(R/2)) := by rwa [show 2*(R/2) = R by ring]
  have hplate : (-A,x,(0:State)) ∈ Plate β (J/2) A := by
    change A ≤ - -A ∧ - -A ≤ (⌊A⌋₊:ℝ)+1 ∧ Trajectory.Body.Safe β (2*(J/2)) (- -A) x
    rw [neg_neg]
    exact ⟨le_rfl,(Nat.lt_floor_add_one _).le,h₀'⟩
  let v := forward (Tangent.Radii.radius A A θ 0) x.2.1 X
  let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X
  have hv' : ‖v‖ ≤ Real.exp (7*A)*H :=
    hv.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hA])) hH.le)
  have hsafe : (ν₀).real (h₀.safe s.grid.k)ᶜ ≤ Real.exp (-(crudePrice m+2)*A) := by
    refine h₀.safe_price le_rfl hK ?_ (hex h₀ (neg_neg A) hx hr)
    have hlen : h₀.data.i.length = A := (record_length h₀.pos x).trans (neg_neg A)
    have hclip := ht h₀.data.i (hT.trans_eq hlen.symm) h₀.data.size.strength
    rw [hlen,show crudePrice m+2+1 = crudePrice m+3 by ring] at hclip
    exact hclip
  have hmv := hm (A:=A) le_rfl (by linarith only [hA]) b hplate hq hr' htheta hS hH.le hv' hf rfl
  have hy : -A/100 ≤ -β*A-1 := by
    linarith only [hA,mul_le_mul_of_nonneg_right hβ s.pos.le]
  obtain ⟨i,hi,hu,hG⟩ := b.end_readings hθ' hd₃ hlog (hready (A:=A) le_rfl).2.1
    hy hH.le rfl hprice hmv
  have hit : s.grid.firstFace (b.grid.atTime i) ≤ s.terminalCut := by
    have hu := b.terminal_levels hi
    change _ ≤ s.grid.firstFace (b.grid.atTime b.grid.part.count) at hu
    rw [b.grid.last] at hu
    exact hu
  have hE := hsize b hH.le hx' hv' (X:=X) hf i
  have hread {l : ℕ} (hl : s.terminalCut ≤ l) (hl' : l ≤ s.grid.k)
      {t : ℝ} (hτ : t ∈ s.grid.arc l) (heq : t = -β*A) (p : Cubic.Warm.Ends) :
      Capped ν₀ 4 ((h₀.adjustedForm ((b.terminalMotion i X).response l) a
        hl' hτ v) (Cubic.Warm.sample p)).tangent (H*Real.exp (β/100*A)/radiusTime t^3) := by
    refine hcap b hH.le hx' hv' (X:=X) hf (k:=i) hl' hτ heq.le hsafe p ?_
    subst t
    exact he b h₀' hr' hθ' hc hl (hj₀.trans_lt hj) hl' hτ rfl hy h₁ le_rfl
      hH.le (Or.inr hu) hE hG p
  exact ⟨_,_,_,_,b.terminalMotion i X,a,b.terminalMotion_off X (hit.trans hj₀),
    by simpa only [zero_mul,Real.exp_zero,one_mul] using hf,
    hread hj₀ hj.le (s.grid.arc_right j) ht',
    hread (hj₀.trans (Nat.le_succ j)) hj (s.grid.arc_left _) ht'⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
