import Critical.SpatialRestartRMS
import Critical.AnnulusFrozenAllowance


noncomputable section
namespace Critical.Tangent.Even.Pieces
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance spatialRestartSlotCostUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω Γ : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [mΓ : MeasurableSpace Γ]
    {P : ProbabilityMeasure Ω} (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {ρ a b r e : ℝ} {Y : Γ → (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {W}


set_option maxHeartbeats 230000
variable {π : Measure Γ} [IsFiniteMeasure π]

omit [StandardBorelSpace Ω] in
theorem spatialRMS_single {G : Γ → Tape → ℝ} {center : UnitTorus}
    (hm : Measurable (Function.uncurry G))
    (hl : ∀ t, Localized (Metric.closedBall center ρ) (G t))
    (ha : ∀ t, Bound (tapeLaw W) 128 (G t) a)
    (hb : ∀ t, Bound (tapeLaw W) 256 (G t) b)
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) :
    RawMajor W ρ 128 (fun z => spatialRMS π (fun t => G t z))
      (Real.sqrt (π.real univ)*a) (Real.sqrt (π.real univ)*b) 0 := by
  let F (z : Tape × Γ) := G z.2 z.1
  have hf : Measurable F := hm.comp measurable_swap
  have he := spatialRMS_meas (π:=π) hm
  refine RawMajor.single (x:=center) he he ?_ ?_ ?_ ?_
  · intro x y heq
    exact congrArg (spatialRMS π) (funext fun t => hl t x y heq)
  · exact Bound.rms (F:=F) (μ:=tapeLaw W) (ρ:=π) (p:=64) (by decide) ha₀ hf.aestronglyMeasurable ha
  · exact Bound.rms (F:=F) (μ:=tapeLaw W) (ρ:=π) (p:=128) (by decide) hb₀ hf.aestronglyMeasurable hb
  · simp only [sub_self]
    exact Bound.zero

omit [StandardBorelSpace Ω] in
theorem spatialRMS_key {G : Γ → Tape → ℝ} {n : ℕ} (center : Fin n → UnitTorus)
    (key : Γ → Fin n) (hk : Measurable key)
    (hm : Measurable (Function.uncurry G))
    (hl : ∀ t, Localized (Metric.closedBall (center (key t)) ρ) (G t))
    (ha : ∀ t, Bound (tapeLaw W) 128 (G t) a)
    (hb : ∀ t, Bound (tapeLaw W) 256 (G t) b)
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (i : Fin n) :
    RawMajor W ρ 128 (fun z => spatialRMS π ({t | key t = i}.indicator (fun t => G t z)))
      (Real.sqrt (π.real univ)*a) (Real.sqrt (π.real univ)*b) 0 := by
  let F t (z : Tape) := {u | key u = i}.indicator (fun u => G u z) t
  have he : Measurable (Function.uncurry F) := by
    refine hm.indicator (s:={q | key q.1 = i}) ?_
    exact (hk.comp measurable_fst) (measurableSet_singleton i)
  refine spatialRMS_single (G:=F) (center:=center i) he ?_ ?_ ?_ ha₀ hb₀
  · intro t x y hxy
    by_cases h : key t = i
    · subst i
      simpa [F,Set.indicator] using hl t x y hxy
    simp [F,Set.indicator,h]
  · intro t
    by_cases h : key t = i
    · simpa [F,Set.indicator,h] using ha t
    simpa [F,Set.indicator,h] using
      (Bound.zero (μ:=tapeLaw W) (p:=128) (H:=ℝ)).mono ha₀
  · intro t
    by_cases h : key t = i
    · simpa [F,Set.indicator,h] using hb t
    simpa [F,Set.indicator,h] using
      (Bound.zero (μ:=tapeLaw W) (p:=256) (H:=ℝ)).mono hb₀

end Critical.Tangent.Even.Pieces
