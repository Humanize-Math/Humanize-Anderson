import Critical.TangentDuoSpinRest
import Critical.TangentDuoSpinInitial
import Critical.TangentDuoSpinExcursions
import Critical.SpatialRestartRelayEarly
import Critical.SpatialRestartRelayDiscount
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinLowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
set_option maxRecDepth 3500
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

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}

open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}

open FreeSum
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h

open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical

local notation "L₁" => annulus A θ
local instance duoSpinLowSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinLowBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even


local notation "Z₀" => (ℕ → Ω)
local notation "H₀" => UnitTorusL2
local notation "size" => 15*(D₀*Real.log A)*b.grid.scale i

theorem spin_normal (j : ℕ) (X : Column) (z : Z₀) (p : Ends) :
    let a := b.front j
    let T := b.earlierJet j X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) ((level) j) z
    let v := (forward (r₀) w.2.1.2.1 X).2.1
    Reading.report a.positive (b.spinEarlier j X z) p =
      ((a.S^3:ℝ):ℂ)* -slotOutput a z v T (normalPulse a p.1) (normalPulse a p.2) := by
  intro a T v
  rw [report_normal]
  exact congrArg (fun u : ℂ => ((a.S^3:ℝ):ℂ)*u)
    (Shot.entry a z v T (normalPulse a p.1) (normalPulse a p.2))

theorem spin_initial_bound (j : ℕ) (X : Column)
    {r P E D : ℝ} (hP : 0 ≤ P)
    (hv : ‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ (b.front j).S*D)
    (hT : Capped ((ν₀).restrict (h.safe ((level) j))) 256 (b.earlierJet j X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) ((level) j)) D)
    (hleg : ∀ z x, EarlyLeg (b.front j) z (normalPulse (b.front j) x) x r P E)
    (p : Ends) :
    Capped ((ν₀).restrict (h.safe ((level) j))) 256
      (fun z => Reading.report (b.front j).positive (b.spinEarlier j X z) p)
      (4*P^2*(b.front j).S*(2*D)) := by
  obtain ⟨Y,hY,hy⟩ := hT
  have hn := hY.pos
  have hc : Bound ((ν₀).restrict (h.safe ((level) j))) 256 (fun _ => D) D :=
    (Bound.constant (μ:=ν₀) (Real.norm_of_nonneg hn).le).mono_measure Measure.restrict_le_self
  have hs := (b.front j).positive
  rw [two_mul]
  refine (hc.add hY (by decide)).capped.weighted (by positivity) ?_
  filter_upwards [hy] with z hz
  rw [b.spin_normal j X z p,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),norm_neg]
  refine (relay_graph (b.front j) z _ (b.earlierJet j X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) ((level) j) z) hP hv
    (hleg z _) (hleg z _)).trans ?_
  exact mul_le_mul_of_nonneg_left ((add_le_add le_rfl hz).trans (le_abs_self _)) (by positivity)


theorem spin_low (hd : DecisionJets W φ m B)
    (hs : ∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z)
    (hi : i < endIndex) (hw : A ≤ -w.1) (hi₀ : 0 < (level) i)
    (hM : 2+2*φ.radius+2*m.d.φ.radius ≤ D₀*Real.log A)
    (hr : 15*(D₀*Real.log A) ≤ A^3)
    (hp : 2*((size)/5)+2*m.padding φ h.data.i s.grid 0 ≤ (size))
    (ha : 16 ≤ Real.exp (β*A)) (hA : 1152 ≤ A)
    (hsl : Alarm.Thermal.Slender (b.grid.atTime i))
    (a : PulseInitial q) {o : ℕ} (ho : 1 ≤ o) (hc : a.C ≤ A)
    (hR : a.C ≤ D₀*Real.log A) (hH : 0 ≤ H)
    (hh : b.SpinInitial i X H (A^o))
    (hfee : let S := (b.front i).S
            let P₀ := 12*(A^o)^2
            let D := A^o * H/S
            let E := Real.exp (-(a.γ*(D₀*Real.log A)))
            2*((S^3*earlyCost P₀ E S)*(2*D)) ≤ A^(-80:ℝ)*H) :
    b.SpinCalm hi X H 0 ∧
      ∀ p : Atom, Capped ((ν₀).restrict (h.safe ((level) i))) 256
        (fun z => Reading.report (b.front i).positive (b.spinEarlier i X z) p)
          (A^(1+5*o)*H) := by
  let S := (b.front i).S
  let P₀ := 12*(A^o)^2
  let D := A^o*H/S
  let E := Real.exp (-(a.γ*(D₀*Real.log A)))
  let S₁ := h.safe ((level) i)
  let R := D₀*Real.log A*b.grid.scale i
  have hr' : 0 < b.grid.scale i := Real.exp_pos _
  have h₁ : 2 ≤ D₀*Real.log A := by linarith only [hM,φ.radius_nonneg,m.d.φ.radius_nonneg]
  have h₂ : 0 < R := mul_pos (zero_lt_two.trans_le h₁) hr'
  have hS : 0 < S := (b.front i).positive
  have hv : ‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ (b.front i).S*D := by
    refine le_trans hh.2.1 ?_
    change A^o * H ≤ S*(A^o * H/S)
    rw [mul_div_cancel₀ _ hS.ne']
  have hP : 1 ≤ A^o := one_le_pow₀ (by linarith only [s.large])
  have hP' : 1 ≤ P₀ := by unfold P₀; linarith only [one_le_pow₀ (n:=2) hP]
  have hm' : D₀*Real.log A = R/Real.exp (b.grid.atTime i) :=
    (mul_div_cancel_right₀ _ hr'.ne').symm
  let v := s.flat_shot b.grid i
  obtain ⟨hl,hu⟩ := a.leg h v.bound v.arc hsl h₂ hP
    (hc.trans (le_self_pow₀ (by linarith only [s.large]) (Nat.ne_of_gt ho)))
    (hR.trans_eq hm') hh.1
  have he : initialError a.γ R (b.grid.atTime i) = E := by unfold initialError;rw [←hm']
  have he₀ : 0 ≤ E := (Real.exp_pos _).le
  have he₁ : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg a.pos.le (zero_le_two.trans h₁)))
  have hleg (z : Z₀) (y : UnitTorus) :
      EarlyLeg (b.front i) z (normalPulse (b.front i) y) y (initialRadius R) P₀ E := by
    rw [←he]
    exact hl z y
  let V := b.earlierJet i X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) ((level) i)
  have hc' : Capped ((ν₀).restrict S₁) 128 V D := by
    have hc₀ := hh.2.2.short Set.univ (K:=0) (by
      rw [mul_zero,Real.exp_zero,Measure.real_def,Measure.restrict_apply_univ]
      exact measureReal_le_one)
    rw [Measure.restrict_univ,neg_zero,Real.exp_zero,mul_one] at hc₀
    exact hc₀
  constructor
  swap
  · intro p
    have ht := b.spin_initial_bound i X (zero_le_one.trans hP') hv hh.2.2 hleg p
    apply ht.mono
    have hs' := (b.front i).positive
    change 4*(12*(A^o)^2)^2*(b.front i).S*(2*(A^o*H/(b.front i).S)) ≤ _
    rw [pow_add,pow_one,Nat.mul_comm 5 o,pow_mul]
    refine le_trans (b:=1152*(A^o)^5*H) (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA
        (pow_nonneg (zero_le_one.trans hP) _)) hH)
    field_simp
    ring
  intro t u Q ν p h₃ h₄
  have hp₀ := b.spin_prefix hi t u ha
  have hq : MeasurableSet Q := (h.safe_meas v.bound).inter (rest_event _ _ _ _ _)
  have hT := hc'.mono_measure (Measure.restrict_mono (show Q ⊆ S₁ from fun _ hz => hz.1) le_rfl)
  let F := fun z => Reading.report (b.front i).positive (b.spinEarlier i X z) p
  refine Capped.mono (relay_twin_rows (b.front i) V F (forward (r₀) w.2.1.2.1 X).2.1
    hP' he₀ he₁ hv hq hT hleg hp₀.left hp₀.right p (fun z => b.spin_normal i X z p) ?_) hfee
  have hrest := b.spin_rest hd hs hi X hw hi₀ hM hr (by
    simp only [Method.cost,Finset.range_zero,Finset.sum_empty,add_zero]
    rw [show (size) = 15*R by unfold R;ring]
    positivity) (by simpa only [Method.cost,Finset.range_zero,Finset.sum_empty,add_zero] using hp) (tile t u) hp₀
  · filter_upwards [hrest] with z hz hz₁ hz₂
    have hz' := hz hz₁ hz₂
    have sub (y : UnitTorus) (hy : dist y (tile t u) ≤ 3/2*R) {r : ℝ} (hd : r ≤ R/5)
        (u' : UnitTorusDomain) (h₀' : Screen.Supported u' (testing r y)) :
        Screen.Supported u' (testing ((size)/5) (tile t u)) := by
      rw [show (size) = 15*R by unfold R;ring]
      exact spin_rest_inside (hy.trans (by linarith only [h₂])) h₂.le hd h₀'
    have hcmp (y : UnitTorus) (hy : dist y (tile t u) ≤ 3/2*R) :
        let b' := b.front i
        ‖b'.G z.1 (normalPulse b' y)-b'.G z.2 (normalPulse b' y)‖ ≤ E/b'.S := by
      rw [←he]
      exact hu (x:=y) (y:=y) (by rw [dist_self];positivity)
        (fun u' hv' => (hz' u' (sub y hy le_rfl u' hv')).1)
    exact ⟨hcmp _ h₃,hcmp _ h₄,fun u' hu' =>
      (hz' u' (sub p.2 h₄ (by unfold initialRadius;linarith only [h₂]) u' hu')).2⟩

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
