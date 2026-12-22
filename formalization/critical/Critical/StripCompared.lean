import Critical.StripOld
import Critical.RadialCompareHold

/-! A projected estimate for the mean at the old radius gives the
actual transfer at a new recording length. Scheme changes are charged
as jumps, and measurement corrections occur only twice. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
open Trajectory (StripChain)
variable {L R A u c : ℝ} {a b : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x : State}

def lastValue (P : ProbabilityMeasure Ω) (b : Course (Space Ω) m) :=
  heightAt b P b.r.k (b.r.logPoint b.r.k)

def Compared (P : ProbabilityMeasure Ω) (a b : Course (Space Ω) m)
    (p : StripChain State (-L) (-N)) (x : State) (K c R u : ℝ) : Prop :=
  OldRadial b P R ∧ |2*Real.pi^2/a.i.variance-N| ≤ N/4 ∧
  ∃ (q₀ a₀ : ℝ) (z w : ℕ → ℝ),
    |2*Real.pi^2/q₀-L| ≤ N/4 ∧ u = a₀/q₀ ∧
    p.Travels x z w (K*Real.exp (-c*N)) ∧
    (∀ j < p.n, |z (j+1)-w j| ≤ K*Real.exp (-c*N)) ∧
    |a₀-(Real.exp (-β*L))^2*z 0| ≤ R/60*q₀ ∧
    |lastValue P b-(Real.exp (-β*L))^2*z p.n| ≤ R/60*a.i.variance

theorem compared_eventually (hK : 0 < K) (hc : 0 < c) (hR : 0 < R) :
    ∀ᶠ N in atTop, ∀ {L : ℝ} {p : StripChain State (-L) (-N)}
      {x : State} {a b : Course (Space Ω) m} {A u : ℝ},
      N ≤ L → L ≤ 2*N → (p.n:ℝ) ≤ K*N^5 → Sync a b → Tie a P →
      b.r.logPoint b.r.k = -β*L → Compared P a b p x K c R u →
        Nonempty (Transfer a P R A u (-β*L)) := by
  filter_upwards [StripChain.hold_eventually hK hc hR,eventually_gt_atTop 0] with N hf hN
  intro L p x a b A u hl hu hn hs hj ht hh
  obtain ⟨ho,h₁,q₀,a₀,z,w,h₀,he,hv,hj',ha,hb⟩ := hh
  have hd : Real.exp (-β*L) ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr q.beta.le) (hN.le.trans hl))⟩
  obtain ⟨d,h⟩ := hf hv hj' hn hu h₀ h₁ he hd ha hb
  exact hs.transfer hj ho ht d h

end Critical.Shield.Method.Vary
