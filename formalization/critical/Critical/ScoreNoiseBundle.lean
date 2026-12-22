import Critical.ScoreNoiseExternal

/-! Assemble a family of conditional lines into one process. -/
noncomputable section
namespace Critical.ScoreNoise.External
open PAM4D FixedMass MeasureTheory ProbabilityTheory Filter Set
open scoped FixedMass NNReal ENNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable {T Y : Type} [MeasurableSpace T] [MeasurableSpace Y]
  {P : ProbabilityMeasure T} {v : ℝ≥0} {n : ℕ} {R : ℝ}
  (μ : Measure Y) [IsProbabilityMeasure μ]
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure T)) (hv : v ≠ 0)
  (f : Y → Line T n R)
  (hm : ∀ k < n, Measurable (fun z : (Y × (Fin k → T)) × ℝ => (f z.1.1).m k (z.1.2,z.2)))
  (hh : ∀ k < n, Measurable (fun z : (Y × (Fin k → T)) × ℝ => (f z.1.1).h k (z.1.2,z.2)))

def bundle : Process (μ.prod (Seed.product P : Measure (ℕ → T))) W v n R where
  filtration := filtration Y T
  Z k x := x.2 k
  m k z := (f z.1.1).m k (past k z.1.2,z.2)
  h k z := (f z.1.1).h k (past k z.1.2,z.2)
  nondegenerate := hv
  initial := fresh μ P v (initial P v)
  fresh k _ := fresh μ P v (layer P v k)
  mean k hk := (hm k hk).comp (prior (T := T) (Y := Y) k)
  direction k hk := (hh k hk).comp (prior (T := T) (Y := Y) k)
  bound k hk z := (f z.1.1).bound k hk (past k z.1.2) z.2

theorem bundle_regular : (bundle μ W hv f hm hh).Regular := by
  apply Process.regular
  · intro k hk x
    exact (f x.1).curve k hk (past k x.2)
  intro k hk
  have hl : (μ.prod (Seed.product P : Measure (ℕ → T))).map
      (fun z : Tape Y T => z.2 k) = (P : Measure T) := by
    change Measure.map ((fun z : ℕ → T => z k) ∘ (@Prod.snd Y (ℕ → T)))
      (μ.prod (Seed.product P : Measure (ℕ → T))) = _
    rw [← Measure.map_map (measurable_pi_apply k) measurable_snd,
      Measure.map_snd_prod,measure_univ,one_smul,Seed.projection_law]
  exact weak_pair W
    (r := fun z : Tape Y T => (z.1,past k z.2)) (Z := fun z => z.2 k)
    (m := fun z => (f z.1.1).m k (z.1.2,z.2))
    (h := fun z => (f z.1.1).h k (z.1.2,z.2)) (R := R)
    (measurable_fst.prodMk ((measurable_past k).comp measurable_snd))
    ((measurable_pi_apply k).comp measurable_snd) hl (past_independent μ P k)
    (hm k hk) (hh k hk) (fun z => (f z.1).bound k hk z.2)
    (fun z => (f z.1).curve k hk z.2)

end Critical.ScoreNoise.External
