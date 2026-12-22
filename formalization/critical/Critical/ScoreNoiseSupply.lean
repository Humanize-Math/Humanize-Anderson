import Critical.ScoreNoiseProcess
import Critical.SeedNoise
import Mathlib.Algebra.BigOperators.Option

/-!
# Freshness for the independent seed supply and the Gaussian line

Time zero is the scalar anchor. At step j+1 the j-th auxiliary
white-noise sample is revealed. All later samples remain untouched.
-/
noncomputable section
namespace Critical.ScoreNoise
open PAM4D FixedMass MeasureTheory ProbabilityTheory Finset
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {T : Type*} [mT : MeasurableSpace T]

abbrev Space (T : Type*) := (ℕ → T) × ℝ

def observed (T : Type*) [MeasurableSpace T] : Option ℕ → MeasurableSpace (Space T)
  | none => MeasurableSpace.comap Prod.snd inferInstance
  | some i => MeasurableSpace.comap (fun z => z.1 i) inferInstance

theorem observed_le (i : Option ℕ) : observed T i ≤ (inferInstance : MeasurableSpace (Space T)) := by
  cases i with
  | none => exact measurable_snd.comap_le
  | some j => exact ((measurable_pi_apply j).comp measurable_fst).comap_le

theorem independent (P : ProbabilityMeasure T) (v : ℝ≥0) :
    iIndep (observed T) ((Seed.product P : Measure (ℕ → T)).prod (gaussianReal 0 v)) := by
  let ρ := (Seed.product P : Measure (ℕ → T))
  let γ := gaussianReal 0 v
  let μ := ρ.prod γ
  refine (iIndep_iff _ _).mpr ?_
  intro s f hf
  let u := s.eraseNone
  have h (j : ℕ) : ∃ A : Set T, MeasurableSet A ∧
      (j ∈ u → f (some j) = (fun z : Space T => z.1 j) ⁻¹' A) := by
    by_cases hj : j ∈ u
    · obtain ⟨A,hA,hfA⟩ := hf (some j) (mem_eraseNone.mp hj)
      exact ⟨A,hA,fun _ => hfA.symm⟩
    · exact ⟨Set.univ,MeasurableSet.univ,fun he => (hj he).elim⟩
  choose A hA he using h
  let S (j : ℕ) := (fun x : ℕ → T => x j) ⁻¹' A j
  let U := ⋂ j ∈ u, S j
  have hS (j) (hj : j ∈ u) :
      f (some j) = S j ×ˢ (Set.univ : Set ℝ) := by
    rw [he j hj]
    ext z
    simp [S]
  have hρ : ρ U = ∏ j ∈ u, μ (f (some j)) := by
    refine ((Seed.projections_independent P).iIndep.meas_biInter
      (S := u) (s := S) (fun j _ => ⟨A j,hA j,rfl⟩)).trans ?_
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hS j hj,Measure.prod_prod,measure_univ,mul_one]
  by_cases hn : none ∈ s
  · obtain ⟨B,_,hfB⟩ := hf none hn
    have hB : f none = (Set.univ : Set (ℕ → T)) ×ˢ B := by
      rw [← hfB]
      ext z
      simp
    have hs : s = u.insertNone := by rw [show u = s.eraseNone from rfl,insertNone_eraseNone,
      insert_eq_of_mem hn]
    have hc : (⋂ i ∈ u.insertNone, f i) = U ×ˢ B := by
      ext z
      simp only [Set.mem_iInter,forall_mem_insertNone,Set.mem_prod,U]
      rw [hB]
      simp only [Set.mem_prod,Set.mem_univ,true_and]
      constructor
      · exact fun hz => ⟨fun j hj => (hS j hj ▸ hz.2 j hj : z ∈ S j ×ˢ Set.univ).1,hz.1⟩
      · exact fun hz => ⟨hz.2,fun j hj => by rw [hS j hj]; exact ⟨hz.1 j hj,trivial⟩⟩
    change μ (⋂ i ∈ s, f i) = ∏ i ∈ s, μ (f i)
    rw [hs,hc,prod_insertNone,hB,← hρ,Measure.prod_prod,Measure.prod_prod,measure_univ,
      one_mul,mul_comm]
  · have hs : s = u.map Function.Embedding.some := by
      rw [show u = s.eraseNone from rfl,map_some_eraseNone, erase_eq_of_not_mem hn]
    have hc : (⋂ i ∈ u.map Function.Embedding.some, f i) = U ×ˢ (Set.univ : Set ℝ) := by
      ext z
      simp only [Set.mem_iInter,Finset.forall_mem_map,Function.Embedding.some_apply,
        Set.mem_prod,U,Set.mem_univ,and_true]
      constructor
      · exact fun hz j hj => (hS j hj ▸ hz j hj : z ∈ S j ×ˢ Set.univ).1
      · intro hz j hj
        rw [hS j hj]
        exact ⟨hz j hj,trivial⟩
    change μ (⋂ i ∈ s, f i) = ∏ i ∈ s, μ (f i)
    rw [hs,hc,prod_map,Measure.prod_prod,measure_univ,mul_one]
    exact hρ

def time : Option ℕ → ℕ
  | none => 0
  | some i => i+1

def history (T : Type*) [MeasurableSpace T] :
    Filtration ℕ (inferInstance : MeasurableSpace (Space T)) where
  seq j := ⨆ i ∈ {i | time i < j}, observed T i
  mono' _ _ hj := biSup_mono fun _ hi => lt_of_lt_of_le hi hj
  le' _ := iSup₂_le fun i _ => observed_le i

theorem prior_independent (P : ProbabilityMeasure T) (v : ℝ≥0) (i : Option ℕ) :
    Indep (history T (time i)) (observed T i)
      ((Seed.product P : Measure (ℕ → T)).prod (gaussianReal 0 v)) := by
  have h := indep_iSup_of_disjoint observed_le (independent P v)
    (S := {j | time j < time i}) (T := {i}) (by simp)
  rw [_root_.iSup_singleton] at h
  exact h

theorem reveal (i : Option ℕ) : observed T i ≤ history T (time i+1) :=
  le_iSup₂_of_le i (Nat.lt_succ_self _) le_rfl

theorem initial (P : ProbabilityMeasure T) (v : ℝ≥0) :
    Fresh ((Seed.product P : Measure (ℕ → T)).prod (gaussianReal 0 v)) (history T)
      0 Prod.snd (gaussianReal 0 v) := by
  refine ⟨Measurable.of_comap_le (reveal none),?_,prior_independent P v none⟩
  rw [Measure.map_snd_prod,measure_univ,one_smul]

theorem layer (P : ProbabilityMeasure T) (v : ℝ≥0) (j : ℕ) :
    Fresh ((Seed.product P : Measure (ℕ → T)).prod (gaussianReal 0 v)) (history T)
      (j+1) (fun z => z.1 j) (P : Measure T) := by
  refine ⟨Measurable.of_comap_le (reveal (some j)),?_,prior_independent P v (some j)⟩
  change Measure.map ((fun x : ℕ → T => x j) ∘ Prod.fst)
    ((Seed.product P : Measure (ℕ → T)).prod (gaussianReal 0 v)) = _
  rw [← Measure.map_map (measurable_pi_apply j) measurable_fst,
    Measure.map_fst_prod,measure_univ,one_smul,Seed.projection_law]

def process {P : ProbabilityMeasure T} (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure T))
    {v : ℝ≥0} (hv : v ≠ 0) {n : ℕ} {R : ℝ}
    (m h : ℕ → Space T → RealTorusL2)
    (hm : ∀ j < n, Measurable[history T (j+1)] (m j))
    (hh : ∀ j < n, Measurable[history T (j+1)] (h j))
    (hb : ∀ j < n, ∀ z, ‖h j z‖ ≤ R) :
    Process (Seed.product P : Measure (ℕ → T)) W v n R where
  filtration := history T
  Z j x := x j
  m := m
  h := h
  nondegenerate := hv
  initial := initial P v
  fresh j _ := layer P v j
  mean := hm
  direction := hh
  bound := hb

end Critical.ScoreNoise
