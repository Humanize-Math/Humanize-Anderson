import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-!
Sections 2–3. The law space X has its complete comparison metric. K is a
compact parameter set at a single observation scale (one can normalize
each of the different compact sets to fit into the same box). An index i
includes both the final length and its coupling error.
-/
noncomputable section
open Filter Topology
namespace Critical

structure Scheme (I K X : Type*) where
  cutoff : Filter I
  law : I → ℝ → X
  base : I → ℝ
  width : I → ℝ
  width_pos : ∀ i, 0 < width i
  data : I → ℝ → ℕ → K
  coarse : ℕ → K → X
  mass : ℕ → K → ℝ
  error : ℕ → ℝ
  drift : ℕ → ℝ

namespace Scheme
variable {I K X : Type*} (S : Scheme I K X)

def displaced (i : I) (a : ℝ) : X := S.law i (S.base i + S.width i * a)

def delta (p q : ℕ → K) (j : ℕ) : ℝ := S.mass j (q j) - S.mass j (p j)

variable [TopologicalSpace K] [MetricSpace X]

/-- At each fixed scale the estimates hold eventually in the terminal index.
This order permits arbitrary rates of convergence of the terminal errors. -/
structure Approximation : Prop where
  coarse_cont : ∀ j, Continuous (S.coarse j)
  mass_cont : ∀ j, Continuous (S.mass j)
  small : Tendsto S.error atTop (𝓝 0)
  small_drift : Tendsto S.drift atTop (𝓝 0)
  shadow : ∀ (i : ℕ → I) (a : ℕ → ℝ) (m : ℝ),
    Tendsto i atTop S.cutoff → Tendsto a atTop (𝓝 m) →
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      dist (S.displaced (i n) (a n)) (S.coarse j (S.data (i n) (a n) j)) ≤ S.error j
  shift : ∀ (i : ℕ → I) (a : ℕ → ℝ) (m : ℝ),
    Tendsto i atTop S.cutoff → Tendsto a atTop (𝓝 m) →
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      |S.delta (S.data (i n) 0) (S.data (i n) (a n)) j - a n| ≤ S.drift j

def Recorded (p : ℕ → K) : Prop :=
  ∃ (i : ℕ → I) (a : ℕ → ℝ) (m : ℝ),
    Tendsto i atTop S.cutoff ∧ Tendsto a atTop (𝓝 m) ∧
    Tendsto (fun n => S.data (i n) (a n)) atTop (𝓝 p)

/-- Equation (limrep) together with the data that produced it. -/
def Represents (p : ℕ → K) (μ : X) : Prop :=
  S.Recorded p ∧ ∀ᶠ j in atTop, dist μ (S.coarse j (p j)) ≤ S.error j

def Realizes (p : ℕ → K) (m : ℝ) (μ : X) : Prop :=
  ∃ q, S.Represents q μ ∧ Tendsto (S.delta p q) atTop (𝓝 m)

theorem shift_limit (h : S.Approximation) {i : ℕ → I} {a : ℕ → ℝ} {m : ℝ}
    {p q : ℕ → K} (hi : Tendsto i atTop S.cutoff) (ha : Tendsto a atTop (𝓝 m))
    (hp : Tendsto (fun n => S.data (i n) 0) atTop (𝓝 p))
    (hq : Tendsto (fun n => S.data (i n) (a n)) atTop (𝓝 q)) :
    Tendsto (S.delta p q) atTop (𝓝 m) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.shift i a m hi ha, h.small_drift.eventually (gt_mem_nhds hε)]
    with j hj hεj
  rw [Real.dist_eq]
  have h₁ := (h.mass_cont j).continuousAt.tendsto.comp (tendsto_pi_nhds.mp hp j)
  have h₂ := (h.mass_cont j).continuousAt.tendsto.comp (tendsto_pi_nhds.mp hq j)
  exact lt_of_le_of_lt (le_of_tendsto (((h₂.sub h₁).sub ha).abs) hj) hεj

/-- Two limits in distinct variables. No choice of a diagonal rate depending
on the coupling error enters the proof. -/
theorem law_limit [CompleteSpace X] (h : S.Approximation)
    {i : ℕ → I} {a : ℕ → ℝ} {m : ℝ} {p : ℕ → K}
    (hi : Tendsto i atTop S.cutoff) (ha : Tendsto a atTop (𝓝 m))
    (hp : Tendsto (fun n => S.data (i n) (a n)) atTop (𝓝 p)) :
    ∃ μ, S.Represents p μ ∧ Tendsto (fun n => S.displaced (i n) (a n)) atTop (𝓝 μ) := by
  let f := fun n => S.displaced (i n) (a n)
  let g := fun j n => S.coarse j (S.data (i n) (a n) j)
  have hg (j : ℕ) : Tendsto (g j) atTop (𝓝 (S.coarse j (p j))) :=
    (h.coarse_cont j).continuousAt.tendsto.comp (tendsto_pi_nhds.mp hp j)
  have hf : CauchySeq f := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨j, hj, hj'⟩ := ((h.shadow i a m hi ha).and
      (h.small.eventually (gt_mem_nhds (show 0 < ε/4 by linarith)))).exists
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hj.and (Metric.tendsto_nhds.mp (hg j)
      (ε/4) (by linarith)))
    refine ⟨N, fun k hk l hl => ?_⟩
    have aux (n) (hn : N ≤ n) : dist (f n) (S.coarse j (p j)) < ε/2 := by
      have h₁ : dist (f n) (g j n) ≤ S.error j := (hN n hn).1
      linarith [(hN n hn).2, dist_triangle (f n) (g j n) (S.coarse j (p j))]
    linarith [aux k hk, aux l hl, dist_triangle_right (f k) (f l) (S.coarse j (p j))]
  obtain ⟨μ, hμ⟩ := cauchySeq_tendsto_of_complete hf
  refine ⟨μ, ⟨⟨i,a,m,hi,ha,hp⟩, ?_⟩, hμ⟩
  filter_upwards [h.shadow i a m hi ha] with j hj
  exact le_of_tendsto (hμ.dist (hg j)) hj

variable [CompactSpace K] [FirstCountableTopology K] [CompleteSpace X]

theorem extract (h : S.Approximation) {i : ℕ → I} {a : ℕ → ℝ} {m : ℝ}
    {p : ℕ → K} (hi : Tendsto i atTop S.cutoff) (ha : Tendsto a atTop (𝓝 m))
    (hp : Tendsto (fun n => S.data (i n) 0) atTop (𝓝 p)) :
    ∃ μ, S.Realizes p m μ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => S.displaced (i (φ n)) (a (φ n))) atTop (𝓝 μ) := by
  obtain ⟨q,φ,hφ,hq⟩ := CompactSpace.tendsto_subseq (fun n => S.data (i n) (a n))
  have hi' := hi.comp hφ.tendsto_atTop
  have ha' := ha.comp hφ.tendsto_atTop
  obtain ⟨μ,hμ,hlim⟩ := S.law_limit h hi' ha' hq
  exact ⟨μ, ⟨q,hμ,S.shift_limit h hi' ha' (hp.comp hφ.tendsto_atTop) hq⟩, φ,hφ,hlim⟩

end Scheme
end Critical
