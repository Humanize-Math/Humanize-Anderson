import Critical.TransitArcJetResponse
import Critical.TransitArcJetForces
import Critical.TangentFlowSpaceAllFaces

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcJetMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 890000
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

namespace Room

local instance arcJetMotionSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcJetMotionBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Channel
open scoped ScoreNoise

open Tangent.Cylindrical.Local

open LinearFlow.Meter Lens.Annular


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual
open Tangent.Even

def RawSwitch {x : State} (h : s.Room (-A,x,0)) (hj : j < s.grid.k) (v : Input) (σ b C : ℝ) : Prop :=
  ∃ (Γ I : Type) (_inst : MeasurableSpace Γ) (n : ℕ) (d : h.RawMotion n Γ I) (c : ℝ),
    d.off (j+1) ∧ |c| ≤ Real.exp (C*A)*σ ∧
      h.SwitchSamples hj (d.response j) (d.response (j+1)) c v σ b

def MatchLaw (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B C D₁ A : ℝ) : Prop :=
  ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0))
    {j : ℕ} (hj : j < s.grid.k) {v : Input} {σ b : ℝ},
    (∀ᶠ u in 𝓝 (-A,x,(0:State)), s.Room u) → ‖x.2.1‖ ≤ 1 →
    0 ≤ σ → ‖v‖ ≤ Real.exp (7*A)*σ → h.RawSwitch hj v σ b C → h.MatchedSwitch hj v σ b D₁

theorem match_laws (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B C : ℝ) (hp : m.Profiles) :
    ∃ D₁ : ℝ, ∀ᶠ A in atTop, MatchLaw W φ m B C D₁ A := by
  obtain ⟨r,hr,h₀⟩ := tangent_caps W φ m B hp
  let D₁ := max (r+7) (C+crudePrice m/2)
  refine ⟨D₁,?_⟩
  filter_upwards [h₀,RawMotion.travel_all W φ m B,RawMotion.response_caps W φ m B,
    eventually_ge_atTop (4*φ.radius),eventually_ge_atTop (1:ℝ)]
    with A ha ht hu hφ hn s x h j hj v σ b hw hg hσ hv hm
  obtain ⟨Γ,I,hΓ,n,d,c,hoff,hc,hq⟩ := hm
  have he : h.data.i.ε * φ.radius < 1 / 2 := by
    have hh : h.data.i.ε = Real.exp (-(-(-A))) := record_scale h.pos x
    rw [hh,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [hn,hφ,Real.add_one_le_exp A]
  obtain ⟨p,h₁,_⟩ := ht h he d hj.le (s.grid.arc_right j)
  obtain ⟨p',h₂,_⟩ := ht h he d hj (s.grid.arc_left (j+1))
  have ha' := zero_le_one.trans hn
  have hk : 7 ≤ D₁ := le_trans (by linarith only [hr]) (le_max_left _ _)
  have hc' (l : ℕ) (hl : l ≤ s.grid.k) :
      Capped ν₀ 4 (h.correctedJet (d.response l) c l v) (2*(Real.exp (D₁*A)*σ)) := by
    have hx : Capped ν₀ 4 (fun z => (c:ℂ) • d.response l z) (Real.exp (D₁*A)*σ) := by
      refine Capped.mono ((hu h d l hl).weighted (C:=|c|) (abs_nonneg _) ?_) ?_
      · exact .of_forall fun z => by rw [_root_.norm_smul (c:ℂ) (d.response l z),Complex.norm_real,Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans ?_
      rw [mul_right_comm _ σ,←Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hσ
      linarith only [mul_le_mul_of_nonneg_right (show C+crudePrice m/2 ≤ D₁ from le_max_right _ _) ha']
    rw [two_mul]
    refine Capped.sub ((ha h hw (by change A/2 ≤ - -A;linarith only [hn]) hg v l hl).mono ?_)
      hx (by decide)
    refine (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add,←add_mul]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ha')) hσ
  refine ⟨d.response j,d.response (j+1),p,p',c,h₁,h₂,⟨d.aligned c hw hj hn hoff v,?_,hc' j hj.le,hc' (j+1) hj⟩,hq⟩
  exact (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
    ((norm_fst_le v.2).trans ((norm_snd_le v).trans (hv.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk ha')) hσ)))))

end Room
end Gauge
end Critical.Shield.Method.Vary
