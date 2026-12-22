import Critical.AlarmTestingSamples
import Critical.AlarmTestingExclusion

/-! Countable exceptional sets for the two observable deviations.
Both are tested before insertion. The scales and the endpoints are
independent of the choice of weak limits. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3500

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

variable {α M J : ℝ} {a : RareWeightedProbeFamily} {ha : 0 < α}
    {X : ℕ → Space Ω → ℕ → ℝ}

def index (u : RareWeightedTestIndex) : ℕ := Encodable.encode u

def bill (a : RareWeightedProbeFamily) (u : RareWeightedTestIndex)
    (C : ℝ) (p : ℕ) (r : ℝ) :=
  C*r^2*(1+|Real.log r|)^p*units a u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2

def difference (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (a : RareWeightedProbeFamily)
    {α : ℝ} (ha : 0 < α) (X : ℕ → Space Ω → ℕ → ℝ)
    (u : RareWeightedTestIndex) (n : ℕ) (ω : Space Ω) :=
  ⟪(v n).observedAt u.1 ha ω (a.asLp u.2.1 u.2.2.2.1),
      a.asLp u.2.2.1 u.2.2.2.2⟫_ℝ - X n ω (index u)

def Changes (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ)
    (a : RareWeightedProbeFamily) {α : ℝ} (ha : 0 < α)
    (X : ℕ → Space Ω → ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ R Q i k,
    let u : RareWeightedTestIndex := (j,R,Q,i,k)
    Paid v M (difference v a ha X u) (fun n => bill a u C p ((v n).relative j))

theorem Changes.faults (e : Changes v M a ha X) :
    ∃ d : Faults v M, ∀ ρ z, StrictMono ρ → d.Skips ρ z → ∀ x : Series (v ∘ ρ) z,
      Weighted a (x.observed ha) (fun u n => X (ρ n) (z n) (index u))
        (fun j n => (v (ρ n)).relative j) := by
  obtain ⟨C,p,hC,hh⟩ := e
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hh
  let B (u : RareWeightedTestIndex) n := bill a u C p ((v n).relative u.1)
  have he (u : RareWeightedTestIndex) (hu : J ≤ u.1) :
      Paid v M (difference v a ha X u) (B u) := hJ _ hu _ _ _ _
  obtain ⟨d,hd⟩ := Faults.collect he
  refine ⟨d,fun ρ z ht hz x => ⟨C,p,hC,?_⟩⟩
  filter_upwards [eventually_ge_atTop J] with j hj
  intro R Q i k
  obtain ⟨f,hf,hb⟩ := hd ρ z ht hz (j,R,Q,i,k) hj
  refine ⟨f,hf,hb.mono fun n hn => ?_⟩
  rw [← x.observedAt]
  exact hn

structure Marks (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M J : ℝ) where
  probes : Direct.List
  α : ℝ
  pos : 0 < α
  c : ℝ
  nonnegative : 0 ≤ c
  upper : c ≤ J
  tests : ∀ i, ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ j in atTop,
    Paid v M (fun n ω => (v n).markedAt (j+1) pos (probes.probe i).asLp ω -
      c*‖(probes.probe i).asLp‖^2) (fun _ => E j)

namespace Marks
variable (b : Marks v M J)

theorem faults :
    ∃ d : Faults v M, ∀ ρ z, StrictMono ρ → d.Skips ρ z → ∀ x : Series (v ∘ ρ) z,
      ∀ i, Tendsto (fun p => ‖x.perturbed b.pos.le (b.probes.probe i).asLp p‖^2)
      rareIteratedLimit (𝓝 (b.c*‖(b.probes.probe i).asLp‖^2)) := by
  choose E hE he using b.tests
  choose N hN using fun i => eventually_atTop.mp (he i)
  let Y (u : ℕ × ℕ) n (ω : Space Ω) :=
    (v n).markedAt (u.2+1) b.pos (b.probes.probe u.1).asLp ω -
      b.c*‖(b.probes.probe u.1).asLp‖^2
  have hh (u : ℕ × ℕ) (hu : N u.1 ≤ u.2) : Paid v M (Y u) (fun _ => E u.1 u.2) :=
    hN _ _ hu
  obtain ⟨d,hd⟩ := Faults.collect hh
  refine ⟨d,fun ρ z ht hz x i => rareIteratedLimit_tendsto_iff.mpr fun ε hε => ?_⟩
  filter_upwards [eventually_ge_atTop (N i),
    (hE i).eventually (gt_mem_nhds (half_pos hε))] with j hj hh
  obtain ⟨f,hf,hb⟩ := hd ρ z ht hz (i,j) hj
  filter_upwards [hb,hf.eventually (gt_mem_nhds (half_pos hε))] with n hn hm
  rw [dist_eq_norm,← x.markedAt]
  exact hn.trans_lt (by linarith only [hh,hm])

end Marks
end Critical.Shield.Alarm

