import Critical.AnnulusFreeTapeShift
import Critical.AnnulusRotation

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory PAM4D FixedMass TopologicalSpace Set Filter
open scoped ScoreNoise FixedMass ContinuousMap
local instance whirlTapeSpinFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlTapeSpinMS : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance whirlTapeSpinBS : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 120000
open Cylindrical Cylindrical.Channel

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {l : ℕ} {a : Fin l → Channel}
  {j k : RealTorusL2 →ₗᵢ[ℝ] Directions l}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem rotate_paired {Y E : Type} [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {ν : Measure Y} [IsProbabilityMeasure ν] {X : Y → E × E}
    (hX : Measurable X)
    (hr : ∀ t : ℝ, MeasurePreserving (spinPair t) ((ν.map X).prod (ν.map X))
      ((ν.map X).prod (ν.map X))) {F G : E → ℝ} (hF : Measurable F) (hG : Measurable G)
    (he : ∀ᵐ z ∂ν, F (X z).1 = G (X z).2) :
    ∀ᵐ z ∂ν, ∀ᵐ p ∂ν.prod Turn.arc,
      F (spinPair (-p.2) ((X z).1,(X p.1).1)).1 =
      G (spinPair (-p.2) ((X z).2,(X p.1).2)).1 := by
  let ρ := ν.map X
  haveI : IsProbabilityMeasure ρ := isProbabilityMeasure_map hX.aemeasurable
  have hx : MeasurePreserving X ν ρ := ⟨hX,rfl⟩
  let S := {v : E × E | F v.1 = G v.2}
  have hs : MeasurableSet S := measurableSet_eq_fun
    (hF.comp measurable_fst) (hG.comp measurable_snd)
  have hh : ∀ᵐ v ∂ρ, v ∈ S := (ae_map_iff hX.aemeasurable hs).mpr he
  let T (p : Y × Y) (t : ℝ) := (spinPair (-t) (X p.1,X p.2)).1 ∈ S
  have ht (t : ℝ) : ∀ᵐ p ∂ν.prod ν, T p t :=
    ((hr (-t)).comp (hx.prod hx)).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae hh)
  have hm : MeasurableSet {z : (Y × Y) × ℝ | T z.1 z.2} := by
    exact (spinPair_cont.measurable.comp
      (((hX.comp measurable_fst.fst).prodMk (hX.comp measurable_fst.snd)).prodMk
        measurable_snd.neg)).fst hs
  have hp := (Measure.ae_prod_iff_ae_ae (μ:=ν.prod ν) (ν:=Turn.arc) hm).mpr
    ((Measure.ae_ae_comm (p:=T) hm).mpr (.of_forall ht))
  have h := MeasurePreserving.symm _ (measurePreserving_prodAssoc ν ν Turn.arc)
  exact Measure.ae_ae_of_ae_prod (h.quasiMeasurePreserving.ae hp)

namespace Coupling
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))

theorem probability : IsProbabilityMeasure π.law := ⟨by
  have hu := measure_univ (μ := ν₀)
  rw [← π.left.map_eq,Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ] at hu
  exact hu⟩

def paired (a : Fin l → Channel) (j k : RealTorusL2 →ₗᵢ[ℝ] Directions l)
    (p : (ℕ → Ω) × (ℕ → Ω)) :=
  (Raw.localField W a j p.1,Raw.localField W a k p.2)

variable (a) in
theorem paired_rotation (he : Align j k (shiftBundle l x)) (t : ℝ) :
    let ρ := π.law.map (paired (W:=W) a j k)
    MeasurePreserving (spinPair t) (ρ.prod ρ) (ρ.prod ρ) := by
  letI : IsProbabilityMeasure π.law := π.probability
  let J := shiftBundle l x
  let Z := ((joint W l).induced j W).pullback π.left
  have hm : Measurable (paired (W:=W) a j k) :=
    ((Raw.local_test W a j).measured.comp measurable_fst).prodMk
      ((Raw.local_test W a k).measured.comp measurable_snd)
  refine rotation (W:=Z) hm (fun L => ?_) t
  let A := L.comp (ContinuousLinearMap.inl ℝ (Raw.Tape a) (Raw.Tape a))
  let B := L.comp (ContinuousLinearMap.inr ℝ (Raw.Tape a) (Raw.Tape a))
  let u := probe (Raw.fullShift a) A
  let v := probe (Raw.fullShift a) B
  refine ⟨j.toContinuousLinearMap.adjoint u + j.toContinuousLinearMap.adjoint (J.symm v),?_⟩
  have hu := π.left.quasiMeasurePreserving.ae (local_probe_read W a j A)
  have hv := π.right.quasiMeasurePreserving.ae (local_probe_read W a k B)
  have h := π.shifted_read (project j (J.symm v))
  have hi : shiftBundle l x (project j (J.symm v)) = project k v := by
    rw [he]; exact congrArg (project k) (J.apply_symm_apply _)
  rw [hi] at h
  filter_upwards [hu,hv,h,π.left.quasiMeasurePreserving.ae
    ((joint W l).linear (project j u) (project j (J.symm v)))] with p h₁ h₂ h₃ h₄
  have hL (s r : Raw.Tape a) : L (s,r) = A s + B r := by
    change L (s,r) = L (s,0) + L (0,r)
    rw [← map_add]
    simp
  change (joint W l).read (j (_+_)) p.1 = L (_, _)
  rw [map_add]
  exact h₄.trans ((congrArg₂ (·+·) h₁ (h₃.trans h₂)).trans (hL _ _).symm)

end Coupling

end Critical.Tangent.FreeSum
