import Critical.LocalMaskField
import FixedMass.MicroscopicNoiseLocality

/-! Independence of the full fields supplied to the actual mask algorithm.
The first field is resampled at its constant mode. Every later field is
taken from its own coordinate of the countable product. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

private def ticket {d : ℕ} (a : Fin d) (x : ℝ) : ℝ := if a.val = 0 then x else 0

private theorem tickets (j : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    iIndepFun (fun a : Fin (j+2) => ticket a) μ := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S T _
  have hn (a : Fin (j+2)) (ha : a ≠ 0) : a.val ≠ 0 := fun h => ha (Fin.ext h)
  by_cases h : ∀ a ∈ S, a ≠ 0 → 0 ∈ T a
  · have hs (a : Fin (j+2)) (ha : a ∈ S) (hu : a ≠ 0) :
        ticket a ⁻¹' T a = Set.univ := by
      ext z
      simp only [Set.mem_preimage,ticket,if_neg (hn a hu),h a ha hu,Set.mem_univ]
    by_cases hz : (0 : Fin (j+2)) ∈ S
    · have he : (⋂ a ∈ S, ticket a ⁻¹' T a) = ticket (0 : Fin (j+2)) ⁻¹' T 0 := by
        apply Set.Subset.antisymm (Set.biInter_subset_of_mem hz)
        apply Set.subset_iInter₂
        intro a ha
        rcases eq_or_ne a 0 with rfl|h₁
        · exact Set.Subset.rfl
        · rw [hs a ha h₁]; exact Set.subset_univ _
      rw [he,Finset.prod_eq_single_of_mem _ hz]
      intro a ha h₁
      rw [hs a ha h₁,measure_univ]
    · have he : (⋂ a ∈ S, ticket a ⁻¹' T a) = Set.univ := by
        exact Set.eq_univ_of_forall fun x => Set.mem_iInter₂.mpr fun a ha =>
          (hs a ha (fun h₀ => hz (h₀ ▸ ha))).symm ▸ Set.mem_univ x
      rw [he,measure_univ]
      exact (Finset.prod_eq_one fun a ha => by
        rw [hs a ha (fun h₀ => hz (h₀ ▸ ha)),measure_univ]).symm
  · push_neg at h
    obtain ⟨a,ha,hu,h₀⟩ := h
    have he : ticket a ⁻¹' T a = ∅ := by
      ext z
      simp [ticket,hn a hu,h₀]
    have hi : (⋂ a ∈ S, ticket a ⁻¹' T a) = ∅ :=
      Set.eq_empty_of_subset_empty (he ▸ Set.biInter_subset_of_mem ha)
    rw [hi,measure_empty,Finset.prod_eq_zero ha (by rw [he,measure_empty])]

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)

def entry (a : ℕ) (ω : Space Ω) : FieldSample :=
  match a with
  | 0 => Resampling.field φ (Seed.copy W 0) i ω
  | k+1 => m.d.φ.sample (Seed.copy W (k+1)) (Real.sqrt (r.t (k+1))) ω.1

def source (a : ℕ) (ω : Ω × ℝ) : FieldSample :=
  match a with
  | 0 => Resampling.field φ W i ω
  | k+1 => m.d.φ.sample W (Real.sqrt (r.t (k+1))) ω.1

theorem entry_measurable (a : ℕ) : Measurable (m.entry W φ i r a) := by
  cases a with
  | zero => exact Resampling.field_measurable φ _ i
  | succ k => exact (m.d.φ.measurable_sample _ _).comp measurable_fst

private theorem source_measurable (a : ℕ) : Measurable (m.source W φ i r a) := by
  cases a with
  | zero => exact Resampling.field_measurable φ _ i
  | succ k => exact (m.d.φ.measurable_sample _ _).comp measurable_fst

abbrev supply (P : ProbabilityMeasure Ω) := (normalProduct (Seed.product P) : Measure (Space Ω))

private theorem first_preserving :
    MeasurePreserving (Prod.fst : Space Ω → ℕ → Ω) (supply P) (Seed.product P : Measure (ℕ → Ω)) := by
  refine ⟨measurable_fst,?_⟩
  change ((Seed.product P : Measure (ℕ → Ω)).prod (gaussianReal 0 1)).map Prod.fst = _
  rw [Measure.map_fst_prod,measure_univ,one_smul]

private theorem entry_ae {d : ℕ} (a : Fin d) :
    (fun ω : Space Ω => m.source W φ i r a.val (ω.1 a.val,ticket a ω.2)) =ᵐ[supply P]
      m.entry W φ i r a.val := by
  rcases a with ⟨a,ha⟩
  cases a with
  | zero =>
    filter_upwards [first_preserving.quasiMeasurePreserving.ae
      (Seed.copy_sample W φ 0 i.positive)] with ω he
    change φ.sample (Seed.copy W 0) i.ε ω.1 = φ.sample W i.ε (ω.1 0) at he
    simp only [source,entry,Resampling.field,residual,ticket,if_true,he,constantMode,
      Seed.copy_evaluate]
  | succ k =>
    exact first_preserving.quasiMeasurePreserving.ae
      (Seed.copy_sample W m.d.φ (k+1) (Real.sqrt_pos.mpr (r.pos _))).symm

theorem independent_entries (j : ℕ) :
    iIndepFun (fun a : Fin (j+2) => m.entry W φ i r a.val) (supply P) := by
  let f (a : Fin (j+2)) (ω : ℕ → Ω) := ω a.val
  have hf : iIndepFun f (Seed.product P : Measure (ℕ → Ω)) :=
    (Seed.projections_independent P).precomp Fin.val_injective
  have ht (a : Fin (j+2)) : Measurable (ticket a) := by
    unfold ticket
    split_ifs <;> first | exact measurable_const | exact measurable_id
  have hh := iIndepFun_prodIndependentSources (f := f) (fun _ => measurable_pi_apply _)
    ht hf (tickets j (gaussianReal 0 1))
  exact (hh.comp (fun a => m.source W φ i r a.val) (fun _ => m.source_measurable W φ i r _)).congr
    (fun a => m.entry_ae W φ i r a)

def data (j : ℕ) (ω : Space Ω) : Fin (j+2) → FieldSample :=
  fun a => m.entry W φ i r a.val ω

theorem data_measurable (j : ℕ) : Measurable (m.data W φ i r j) :=
  measurable_pi_lambda _ fun _ => m.entry_measurable W φ i r _

theorem entry_law_zero : (supply P).map (m.entry W φ i r 0) =
    (P : Measure Ω).map (φ.sample W i.ε) :=
  (Resampling.field_law φ (Seed.copy W 0) i).trans (Seed.copy_law W φ 0 i.positive)

theorem entry_law_succ (k : ℕ) : (supply P).map (m.entry W φ i r (k+1)) =
    (P : Measure Ω).map (m.d.φ.sample W (Real.sqrt (r.t (k+1)))) := by
  change (supply P).map (m.d.φ.sample (Seed.copy W (k+1)) _ ∘ Prod.fst) = _
  rw [← Measure.map_map (m.d.φ.measurable_sample _ _) (first_preserving (P := P)).measurable,
    (first_preserving (P := P)).map_eq]
  exact Seed.copy_law _ _ _ (Real.sqrt_pos.mpr (r.pos _))

end Method
end Critical.Shield
