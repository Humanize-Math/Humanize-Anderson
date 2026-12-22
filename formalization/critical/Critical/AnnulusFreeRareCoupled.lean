import Critical.SpatialRestartRelayClosure
import Critical.AnnulusFreeRareBind

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot.Thermal
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Topology Set
open Decay Tangent.Even Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance rareCoupledInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rareCoupledVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "Ends" => UnitTorus × UnitTorus
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
variable {t : ℝ} (ht : 0 < t) (T : Op) (a b : Fn)
variable {r κ : ℝ}




variable {Z Y : Type} {m : MeasurableSpace Z} [m₀ : MeasurableSpace Z] [MeasurableSpace Y]
    {μ : Measure Z} {ν : Measure Y} {p : ℕ} {D : ℝ} {S : Set Z} {Q : Set Y}
    {f : Y → Z} {E : Type} [NormedAddCommGroup E] {V : Z → E}


private theorem coupled_side [IsFiniteMeasure ν] {τ : ℝ} (hf : MeasurePreserving f ν μ)
    (hs : MeasurableSet S) (ht : Q ⊆ f ⁻¹' S)
    (hq : ν.real Q ≤ τ)
    (hV : ∀ ρ : Measure Z, ρ ≤ μ.restrict S → ρ.real Set.univ ≤ τ →
      (∀ B, MeasurableSet B → ρ.real B = ν.real ((f ⁻¹' B) ∩ Q)) → Capped ρ 128 V D) :
    Capped (ν.restrict Q) 128 (fun y => V (f y)) D := by
  let ρ := (ν.restrict Q).map f
  have hh : MeasurePreserving f (ν.restrict Q) ρ := ⟨hf.measurable,rfl⟩
  have hp : ρ ≤ μ.restrict S := by
    refine Measure.le_iff.mpr fun U hU => ?_
    have he := (restrict_law hf hs).measure_preimage (s:=U) hU.nullMeasurableSet
    rw [←he, ←hh.measure_preimage (s:=U) hU.nullMeasurableSet]
    exact (Measure.restrict_mono ht le_rfl) _
  have ht' : ρ.real Set.univ ≤ τ := by
    rw [Measure.real,←hh.measure_preimage (s:=Set.univ) MeasurableSet.univ.nullMeasurableSet,
      Set.preimage_univ,Measure.restrict_apply_univ]
    exact hq
  have hb (B : Set Z) (hB : MeasurableSet B) : ρ.real B = ν.real ((f ⁻¹' B) ∩ Q) := by
    rw [Measure.real,Measure.real,←hh.measure_preimage (s:=B) hB.nullMeasurableSet,
      Measure.restrict_apply (hf.measurable hB)]
  obtain ⟨U,hU,hu⟩ := hV ρ hp ht' hb
  exact ⟨_,hU.lift _ hh,hh.quasiMeasurePreserving.ae hu⟩

open Tangent.Even.Pieces

theorem coupled_alarm [StandardBorelSpace Z] [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) (hs : MeasurableSet S)
    {Q : Set Z} (hq : MeasurableSet Q) {A B τ : ℝ} {F : Z → ℂ}
    (hτ : 2*μ.real (S \ Q) ≤ τ)
    (hh : Capped ((Twin.law μ hm).restrict (Q ×ˢ Q)) 128 (fun z => F z.1 - F z.2) A)
    (hF : ∀ ν : Measure Z, ν ≤ μ.restrict S → ν.real Set.univ ≤ τ →
      (∀ D, MeasurableSet D →
       ν.real D ≤ μ.real (D ∩ (S \ Q)) ∨ ν.real D ≤ (Twin.law μ hm).real ((S \ Q) ×ˢ D)) →
      Capped ν 128 F B) :
    Capped ((Twin.law μ hm).restrict (S ×ˢ S)) 128 (fun z => F z.1 - F z.2) (A+4*B) := by
  let ρ := Twin.law μ hm
  let E := S \ Q
  have he := hs.diff hq
  have h₁ := Twin.first μ hm
  have h₂ := Twin.second μ hm
  have hs₁ : ρ.real (E ×ˢ S) ≤ τ := by
    refine (measureReal_mono (show (E ×ˢ S) ⊆ Prod.fst ⁻¹' E from fun _ hz => hz.1)).trans ?_
    rw [Measure.real,h₁.measure_preimage he.nullMeasurableSet]
    exact (le_mul_of_one_le_left ENNReal.toReal_nonneg one_le_two).trans hτ
  have hs₂ : ρ.real (S ×ˢ E) ≤ τ := by
    refine (measureReal_mono (show (S ×ˢ E) ⊆ Prod.snd ⁻¹' E from fun _ hz => hz.2)).trans ?_
    rw [Measure.real,h₂.measure_preimage he.nullMeasurableSet]
    exact (le_mul_of_one_le_left ENNReal.toReal_nonneg one_le_two).trans hτ
  have hc : Capped (ρ.restrict (E ×ˢ S)) 128 (fun z => F z.1 - F z.2) (B+B) := by
    refine Capped.sub (coupled_side h₁ hs (fun _ hz => hz.1.1) hs₁ ?_)
      (coupled_side h₂ hs (fun _ hz => hz.2) hs₁ ?_) (by decide)
    · intro ν hn ht hb
      refine hF ν hn ht fun D hd => Or.inl ?_
      rw [hb D hd,Measure.real,Measure.real,←h₁.measure_preimage (hd.inter he).nullMeasurableSet]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ hz => ⟨hz.1,hz.2.1⟩)
    · intro ν hn ht hb
      refine hF ν hn ht fun D hd => Or.inr ?_
      rw [hb D hd]
      exact measureReal_mono fun _ hz => ⟨hz.2.1,hz.1⟩
  have hd : Capped (ρ.restrict (S ×ˢ E)) 128 (fun z => F z.1 - F z.2) (B+B) := by
    refine Capped.sub (coupled_side h₁ hs (fun _ hz => hz.1) hs₂ ?_)
      (coupled_side h₂ hs (fun _ hz => hz.2.1) hs₂ ?_) (by decide)
    · intro ν hn ht hb
      refine hF ν hn ht fun D hd => Or.inr ?_
      rw [hb D hd,Measure.real,Measure.real,Twin.exchange hm he hd]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ hz => ⟨hz.1,hz.2.2⟩)
    · intro ν hn ht hb
      refine hF ν hn ht fun D hd => Or.inl ?_
      rw [hb D hd,Measure.real,Measure.real,←h₂.measure_preimage (hd.inter he).nullMeasurableSet]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ hz => ⟨hz.1,hz.2.2⟩)
  rw [show 4*B = B+B+(B+B) by ring]
  refine relay_cover (hs.prod hs) (hq.prod hq) hh ?_
  refine relay_cover ((hs.prod hs).diff (hq.prod hq)) (he.prod hs) hc
    (hd.mono_measure (Measure.restrict_mono ?_ le_rfl))
  rintro z ⟨⟨⟨hz,hz'⟩,hne⟩,hno⟩
  exact ⟨hz,hz',fun hy => hno ⟨⟨hz,fun hx => hne ⟨hx,hy⟩⟩,hz'⟩⟩

end Critical.Shield.Method.Vary.Gauge.Shot.Thermal
