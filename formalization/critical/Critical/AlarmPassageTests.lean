import Critical.AlarmTrackLimits
import Mathlib.Analysis.Normed.Group.Tannery

/-! Identification from the marked terms. The finite equation, the
three linear limits, the summation over prior insertions and the
passage from distributions to the critical energy class are derived. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

theorem dominated_cells {g : ℕ → ℝ} {a : ℕ → ℕ × ℕ → ℝ}
    (hp : ∀ i, Tendsto (a i) rareIteratedLimit (𝓝 (g i)))
    (hb : ∃ r : ℕ → ℝ, Summable r ∧
      ∀ᶠ p in rareIteratedLimit, ∀ i < p.1, ‖a i p‖ ≤ r i) :
    Tendsto (fun p : ℕ × ℕ => ∑ i ∈ Finset.range p.1, a i p)
      rareIteratedLimit (𝓝 (∑' i, g i)) := by
  obtain ⟨r,hr,hb⟩ := hb
  let F (p : ℕ × ℕ) (i : ℕ) := if i < p.1 then a i p else 0
  have ht (i : ℕ) : Tendsto (fun p => F p i) rareIteratedLimit (𝓝 (g i)) := by
    refine (hp i).congr' (Filter.eventually_curry_iff.2 ?_)
    filter_upwards [eventually_gt_atTop i] with j hj
    exact .of_forall fun _ => (if_pos hj).symm
  have he : ∀ᶠ p in rareIteratedLimit, ∀ i, ‖F p i‖ ≤ ‖r i‖ := by
    filter_upwards [hb] with p h i
    unfold F
    split
    · exact (h i ‹_›).trans (le_abs_self _)
    · rw [norm_zero]
      exact norm_nonneg _
  refine (tendsto_tsum_of_dominated_convergence (f := F) hr.norm ht he).congr'
    (.of_forall fun p => ?_)
  rw [tsum_eq_sum (s := Finset.range p.1)]
  · exact Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)
  · exact fun i hi => if_neg (mt Finset.mem_range.mpr hi)

namespace Series
variable (x : Series v z) (d : ℕ) (f : EuclideanRealL2)
    (a : TestingScale (windows v z)) (raw : Bool)

def bulk (k : RareWeakPDETest) (p : ℕ × ℕ) :=
  (v p.2).time * (⟪a.test k p,(x.track p.2).field d p.1 raw f⟫_ℂ).re

def moved (k : RareWeakPDETest) (p : ℕ × ℕ) :=
  (x.track p.2).adjusted d p.1 raw (a.test k p)

def cost (k : RareWeakPDETest) (i : ℕ) (p : ℕ × ℕ) :=
  (v p.2).time * (⟪x.moved d a raw k p,(x.track p.2).cell d i f⟫_ℂ).re

def loss (k : RareWeakPDETest) (p : ℕ × ℕ) :=
  (⟪x.moved d a raw k p-a.test k p,(windows v z p.2).view.adjoint f -
    ((v p.2).time:ℂ) • (x.track p.2).l d f⟫_ℂ).re

structure Contributions (h : EuclideanRealL2) where
  cells : CellLimits (x.R d f)
  potential : ∀ k, Tendsto (x.bulk d f a raw k) rareIteratedLimit
    (𝓝 (∫ y, h y*k.value y*(x.R d f) y))
  defect : ∀ k, Tendsto (x.loss d f a raw k) rareIteratedLimit (𝓝 0)
  changes : ∀ k i, Tendsto (x.cost d f a raw k i) rareIteratedLimit (𝓝 (cells.charge k i))
  bound : ∀ k, ∃ r : ℕ → ℝ, Summable r ∧
    ∀ᶠ p in rareIteratedLimit, ∀ i < p.1, ‖x.cost d f a raw k i p‖ ≤ r i

variable {x d f a raw}

private theorem scalar_finish {u w b c f : ℝ} {D L B V F E : ℕ × ℕ → ℝ}
    (hD : Tendsto D rareIteratedLimit (𝓝 u)) (hL : Tendsto L rareIteratedLimit (𝓝 w))
    (hB : Tendsto B rareIteratedLimit (𝓝 b)) (hV : Tendsto V rareIteratedLimit (𝓝 c))
    (hF : Tendsto F rareIteratedLimit (𝓝 f)) (hE : Tendsto E rareIteratedLimit (𝓝 0))
    (he : ∀ p, D p + L p = F p - B p + V p + E p) :
    u+w-c+b=f := by
  have ha := ((hF.sub hB).add hV).add hE
  have hh := tendsto_nhds_unique ((hD.add hL).congr' (.of_forall he)) ha
  linarith only [hh]

theorem test_kinetic (x : Series v z) (hg : Matrices v) (a : TestingScale (windows v z))
    (d : ℕ) (f : EuclideanRealL2) (k : RareWeakPDETest) :
    Tendsto (fun p : ℕ × ℕ => (v p.2).time*
      (⟪a.test k p,(v p.2).p.a.D ((x.track p.2).u d f)⟫_ℂ).re)
      rareIteratedLimit (𝓝 ⟪k.negativeLaplacianAsLp,x.R d f⟫_ℝ) := by
  obtain ⟨G,hG,hg,ha⟩ := hg
  exact a.kinetic (u := fun n => (x.track n).u d f) hG hg ha
    (x.bound d f) (fun g => (x.limits d).weak g f) k

theorem test_correction (x : Series v z) (hg : Matrices v) (a : TestingScale (windows v z))
    (d : ℕ) (f : EuclideanRealL2) (k : RareWeakPDETest) {σ : ℝ} (hs : 0 < σ)
    (ht : Tendsto (fun n => ((x.track n).level d).s/(v n).time) atTop (𝓝 σ)) :
    Tendsto (fun p : ℕ × ℕ => (v p.2).time*
      (⟪a.test k p,(x.track p.2).l d f⟫_ℂ).re)
      rareIteratedLimit (𝓝 ⟪k.asLp,rareEuclideanCorrection hs (x.R d f)⟫_ℝ) := by
  obtain ⟨G,hG,hg,ha⟩ := hg
  exact a.correction (u := fun n => (x.track n).u d f) hG hg ha
    (fun n => ((x.track n).level d).stage.pos)
    hs ht (x.bound d f) (fun g => (x.limits d).weak g f) k

theorem Contributions.tested (b : x.Contributions d f a raw h)
    (hr : ∀ n, (v n).p.Origin W φ L B) (hg : Matrices v)
    {σ : ℝ} (hs : 0 < σ)
    (ht : Tendsto (fun n => ((x.track n).level d).s/(v n).time) atTop (𝓝 σ)) :
    b.cells.Tested h f hs := by
  intro k
  refine scalar_finish (x.test_kinetic hg a d f k) (x.test_correction hg a d f k hs ht)
    (dominated_cells (b.changes k) (b.bound k)) (b.potential k) (a.forcing k f) (b.defect k) ?_
  intro p
  exact (x.track p.2).test d p.1 f raw (hr p.2) (a.test k p)

theorem Contributions.solution (b : x.Contributions d f a raw h)
    (hT : TalentiSharpSobolev4) (hr : ∀ n, (v n).p.Origin W φ L B) (hg : Matrices v)
    {σ : ℝ} (hs : 0 < σ)
    (ht : Tendsto (fun n => ((x.track n).level d).s/(v n).time) atTop (𝓝 σ)) :
    Nonempty (Solution h (x.R d f) f hs) :=
  b.cells.solution hT (b.tested hr hg hs ht)

end Series
end Critical.Shield.Alarm

