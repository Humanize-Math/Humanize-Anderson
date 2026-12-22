import Critical.AlarmTapeShift
import Critical.AlarmInvariant
import Critical.AlarmTapeCost

/-! A stationary second cumulant for a replayed observable. The
translation is performed on the tape law, so standard Borel structure
is used only for the finite product of continuous fields. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Method Filter Readout
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (j : ℕ)

theorem tape_stationary {V : Space Ω → UnitTorusOperator}
    (T : Tape j → UnitTorusOperator) (hm : ∀ f, Measurable (fun u => T u f))
    (hv : ∀ z, V z = T (m.data W φ i r j z))
    (hc : ∀ x u f, T (move x u) (torusTranslationIsometry x f) =
      torusTranslationIsometry x (T u f))
    {t : ℝ} (ht : 0 < t) (x : UnitTorus) (y : Fin 2 × Bool → UnitTorus) :
    physicalHeatCumulant (supply P) ht (fun _ : Fin 2 => V) ((x + ·) ∘ y) =
      physicalHeatCumulant (supply P) ht (fun _ : Fin 2 => V) y := by
  let D := m.data W φ i r j
  let μ := (supply P).map D
  let Y (a : Fin 2 × Bool → UnitTorus) (k : Fin 2) (u : Tape j) :=
    physicalHeatSmoothedKernel ht (T u) (a (k,false),a (k,true))
  have hm' (a) (k : Fin 2) : Measurable (Y a k) :=
    (innerSL ℂ (physicalHeatVector ht (a (k,false)))).measurable.comp (hm _)
  have pl : MeasurePreserving D (supply P) μ := ⟨m.data_measurable W φ i r j,rfl⟩
  have pr : MeasurePreserving (move x ∘ D) (supply P) μ :=
    (tape_preserving W φ i m r j x).comp pl
  rw [funext hv]
  change uvOrderedCumulant (supply P) (fun k => Y ((x+·) ∘ y) k ∘ D) =
    uvOrderedCumulant (supply P) (fun k => Y y k ∘ D)
  rw [uvOrderedCumulant_comp_measurePreserving pl _ (hm' _),
    ← uvOrderedCumulant_comp_measurePreserving pr (Y ((x+·) ∘ y)) (hm' _)]
  apply uvOrderedCumulant_congr_ae
  intro k
  refine .of_forall fun z => ?_
  change ⟪physicalHeatVector ht (x+y (k,false)),
    T (move x (D z)) (physicalHeatVector ht (x+y (k,true)))⟫_ℂ =
    ⟪physicalHeatVector ht (y (k,false)),T (D z) (physicalHeatVector ht (y (k,true)))⟫_ℂ
  rw [← physicalHeatVector_translate,← physicalHeatVector_translate,hc,
    LinearIsometryEquiv.inner_map_map]

end Critical.Shield.Alarm

