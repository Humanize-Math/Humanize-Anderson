import Critical.AlarmLocalFactors

/-! Passage to the Euclidean equation with no presupposed limiting
multiplication operator for any insertion. -/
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


theorem dominated_branch {g : ℕ → ℝ} {a : ℕ → ℕ × ℕ → ℝ}
    (hp : ∀ i, Tendsto (a i) branch (𝓝 (g i)))
    (hb : ∃ r : ℕ → ℝ, Summable r ∧
      ∀ᶠ p in rareIteratedLimit, ∀ i < p.1, ‖a i p‖ ≤ r i) :
    Tendsto (fun p : ℕ × ℕ => ∑ i ∈ Finset.range p.1, a i p)
      branch (𝓝 (∑' i, g i)) := by
  obtain ⟨r,hr,hb⟩ := hb
  let F (p : ℕ × ℕ) (i : ℕ) := if i < p.1 then a i p else 0
  have ht (i : ℕ) : Tendsto (fun p => F p i) branch (𝓝 (g i)) := by
    refine (hp i).congr' ((Filter.eventually_curry_iff.2 ?_).filter_mono finer)
    filter_upwards [eventually_gt_atTop i] with j hj
    exact .of_forall fun _ => (if_pos hj).symm
  have he : ∀ᶠ p in branch, ∀ i, ‖F p i‖ ≤ ‖r i‖ := by
    filter_upwards [hb.filter_mono finer] with p h i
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

private theorem end_equation {u w b c f : ℝ} {D L B V F E : ℕ × ℕ → ℝ}
    (hD : Tendsto D rareIteratedLimit (𝓝 u)) (hL : Tendsto L rareIteratedLimit (𝓝 w))
    (hB : Tendsto B branch (𝓝 b)) (hV : Tendsto V rareIteratedLimit (𝓝 c))
    (hF : Tendsto F rareIteratedLimit (𝓝 f)) (hE : Tendsto E rareIteratedLimit (𝓝 0))
    (he : ∀ p, D p + L p = F p - B p + V p + E p) :
    u+w-c+b=f := by
  have ha := (((hF.mono_left finer).sub hB).add (hV.mono_left finer)).add (hE.mono_left finer)
  have hh := tendsto_nhds_unique (((hD.add hL).mono_left finer).congr' (.of_forall he)) ha
  linarith only [hh]


namespace Series
variable (x : Series v z) (d : ℕ) (f : EuclideanRealL2)
    (a : TestingScale (windows v z)) (raw : Bool)

structure LocalTests (b : Sparse W v z) (h : EuclideanRealL2) where
  factor : Factors b d
  potential : ∀ k, Tendsto (x.bulk d f a raw k) rareIteratedLimit
    (𝓝 (∫ y, h y*k.value y*(x.R d f) y))
  defect : ∀ k, Tendsto (x.loss d f a raw k) rareIteratedLimit (𝓝 0)
  changes : ∀ k i, Tendsto (fun p => x.cost d f a raw k i p -
    factor.gram (x.R d f) k.asLp i p) rareIteratedLimit (𝓝 0)
  bound : ∀ k, ∃ r : ℕ → ℝ, Summable r ∧
    ∀ᶠ p in rareIteratedLimit, ∀ i < p.1, ‖x.cost d f a raw k i p‖ ≤ r i

variable {x d f a raw} {b : Sparse W v z}

theorem LocalTests.solution (r : x.LocalTests d f a raw b h)
    (hT : TalentiSharpSobolev4) (hr : ∀ n, (v n).p.Origin W φ L B) (hg : Matrices v)
    {σ : ℝ} (hs : 0 < σ)
    (ht : Tendsto (fun n => ((x.track n).level d).s/(v n).time) atTop (𝓝 σ)) :
    Nonempty (Solution h (x.R d f) f hs) := by
  obtain ⟨c,hc⟩ := r.factor.limit (x.R d f)
  have he : c.Tested (x.R d f) h f hs := by
    intro k
    have hu (i : ℕ) : Tendsto (x.cost d f a raw k i) branch
        (𝓝 (c.charge (x.R d f) k i)) := by
      have hh := ((r.changes k i).mono_left finer).add (hc k i)
      simpa only [sub_add_cancel,zero_add] using hh
    refine end_equation (x.test_kinetic hg a d f k) (x.test_correction hg a d f k hs ht)
      (dominated_branch hu (r.bound k)) (r.potential k) (a.forcing k f) (r.defect k) ?_
    intro p
    exact (x.track p.2).test d p.1 f raw (hr p.2) (a.test k p)
  obtain ⟨ω,M,hω,hu,hM,hc,_⟩ := x.morrey_uniform hr b.large d f
  let t := c.cells he hω (by linarith only [hu]) hM (fun y _ => hc y _)
  exact t.solution hT he

end Series
end Critical.Shield.Alarm
