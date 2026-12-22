import Critical.JointHighSchedule

/-! The projection error involves two explicitly specified scalar
measurements on the unsplit probability space, both taken before
the corresponding insertion. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


def input (b : Look Ω m) (j : ℕ) (z : Space Ω) (f : EuclideanRealL2) :=
  terminalSmoothing (1/8) (b.pastTime j) (by norm_num) (b.a.r.pos _)
    ((b.window z).view.adjoint f)

def atDelay (b : Look Ω m) (j : ℕ) (z : Space Ω) :=
  effectivePotential (Mass.green b.a.a (b.pastTime j)) (-(b.a.pre (b.prev j)).V z)

def delayed (b : Look Ω m) (j : ℕ) (z : Space Ω) (f g : EuclideanRealL2) :=
  radiusTime b.x * (⟪b.input j z f,b.atDelay j z (b.input j z g)⟫_ℂ).re

def Paid (P : ProbabilityMeasure Ω) (v : ℕ → Look Ω m) (p : ℝ)
    (Y : ℕ → Space Ω → ℝ) (b : ℕ → ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∃ c > p, ∀ᶠ n in atTop,
    supply P {ω | b n + e n < ‖Y n ω‖} ≤ ENNReal.ofReal (Real.exp (-c*(v n).N))

namespace Journey
variable (a : Journey v W φ L B J rates e K)
    (d : RareWeightedProbeFamily)

set_option maxRecDepth 3500 in
theorem delayed_eq (ω : ℕ → Space Ω) (j n : ℕ) (f g : EuclideanRealL2) :
    ⟪a.observed ω j n f,g⟫_ℝ = (v n).delayed j (ω n) f g := by
  let w := (v n).window (ω n)
  let r := a.medium ω (j,n)
  let S := (a.testing ω).S (j,n)
  change ⟪w.view (w.t • S (r.effective (S (w.view.adjoint f)))),g⟫_ℝ = _
  rw [← ContinuousLinearMap.adjoint_inner_right,real_inner_smul_left,real_pair,
    show S = terminalSmoothing (1/8) ((v n).pastTime j) (by norm_num)
      ((v n).a.r.pos _) from rfl,terminalSmoothing_inner_symmetric,r.symm_eff]
  have he : r.effective = (v n).atDelay j (ω n) := a.screened ω (j,n)
  rw [he]
  rfl

def delta (u : RareWeightedTestIndex) (n : ℕ) (z : Space Ω) :=
  (v n).delayed u.1 z (d.asLp u.2.1 u.2.2.2.1) (d.asLp u.2.2.1 u.2.2.2.2) -
    a.statistic d n z (Alarm.index u)

def Changes (price : ℝ) : Prop :=
  ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ R Q i k,
    let u : RareWeightedTestIndex := (j,R,Q,i,k)
    Paid P v price (a.delta d u) (fun n => bill d u C p ((v n).relative j))

theorem identifies {price : ℝ} (hc : a.Changes d price) :
    Identifies W φ v price (budget rates) := by
  classical
  obtain ⟨C,p,hC,hh⟩ := hc
  obtain ⟨J₀,hJ⟩ := eventually_atTop.mp hh
  let I := {u : RareWeightedTestIndex // J₀ ≤ u.1}
  let cost (i : I) (n : ℕ) := bill d i.val C p ((v n).relative i.val.1)
  have he (i : I) : Paid P v price (a.delta d i.val) (cost i) :=
    hJ _ i.property _ _ _ _
  choose err herr hh using he
  let bad (i : I) (n : ℕ) := {ω | cost i n + err i n < ‖a.delta d i.val n ω‖}
  let test (j : ℕ) := (Encodable.decode (α := I) j).elim
    (fun _ : ℕ => (∅ : Set (Space Ω))) bad
  refine ⟨a.left d,a.right d,test,?_,?_⟩
  · intro j
    unfold test
    cases Encodable.decode (α := I) j with
    | none => exact ⟨price+1,by linarith,.of_forall fun _ => by simp⟩
    | some i => exact hh i
  intro θ ω h hθ _ _ hp hb hz R hR
  apply (a.sub hθ).frozen hR hz
  refine (a.sub hθ).weighted ω ?_ (a.matching d hθ ω h hp)
  refine ⟨C,p,hC,?_⟩
  filter_upwards [eventually_ge_atTop J₀] with j hj
  intro R Q i k
  let u : I := ⟨(j,R,Q,i,k),hj⟩
  refine ⟨err u ∘ θ,(herr u).comp hθ.tendsto_atTop,?_⟩
  filter_upwards [hb (Encodable.encode u)] with n hn
  change ω n ∉ test (Encodable.encode u) (θ n) at hn
  unfold test at hn
  rw [Encodable.encodek] at hn
  rw [delayed_eq]
  exact le_of_not_gt hn

end Journey
end PointCut.Look
end Critical.Shield.Method
