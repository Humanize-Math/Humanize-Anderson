import Critical.LocalRefreshInput

/-! Splitting the original tape at its first entry. The auxiliary
sequence starts at index zero in the independent second supply. -/

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 590000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (j : ℕ)

def splice (z : FieldSample × (ℕ → Ω)) : Tape j :=
  Fin.cases z.1 (fun k : Fin (j+1) =>
    m.d.φ.sample W (Real.sqrt (r.t (k+1))) (z.2 k))

theorem measurable_splice : Measurable (m.splice W r j) := by
  apply measurable_pi_lambda
  intro b
  induction b using Fin.cases with
  | zero => exact measurable_fst
  | succ k =>
    simp only [splice, Fin.cases_succ]
    exact (m.d.φ.measurable_sample W _).comp ((measurable_pi_apply k.val).comp measurable_snd)

theorem raw_split :
    (Seed.product P : Measure (ℕ → Ω)).map (m.raw W φ i r j) =
      (((P : Measure Ω).map (φ.sample W i.ε)).prod
        (Seed.product P : Measure (ℕ → Ω))).map (m.splice W r j) := by
  let μ := (Seed.product P : Measure (ℕ → Ω))
  let g (b : Fin (j+2)) := (m.probeAt φ b.val).sample W (scaleAt i r b.val)
  have hg (b) : Measurable (g b) := UnitTorusMollifier.measurable_sample _ _ _
  let f (b : Fin (j+2)) (ω : ℕ → Ω) := ω b.val
  have hf : iIndepFun f μ := (Seed.projections_independent P).precomp Fin.val_injective
  have hp (b : Fin (j+2)) : μ.map (g b ∘ f b) = (P : Measure Ω).map (g b) := by
    rw [← Measure.map_map (hg b) (Seed.projection P b.val).measurable,
      (Seed.projection P b.val).map_eq]
  have he : μ.map (m.raw W φ i r j) = Measure.pi (fun b => (P : Measure Ω).map (g b)) :=
    ((iIndepFun_iff_map_fun_eq_pi_map
      (fun b => ((hg b).comp (measurable_pi_apply b.val)).aemeasurable)).mp
        (hf.comp g hg)).trans (congrArg Measure.pi (funext hp))
  haveI : ∀ b, IsProbabilityMeasure ((P : Measure Ω).map (g b)) :=
    fun b => isProbabilityMeasure_map (hg b).aemeasurable
  let a (k : Fin (j+1)) (ω : ℕ → Ω) := ω k.val
  have ha : iIndepFun a μ := (Seed.projections_independent P).precomp Fin.val_injective
  let u (k : Fin (j+1)) := g k.succ ∘ a k
  have hu : iIndepFun u μ := ha.comp (fun k => g k.succ) (fun k => hg k.succ)
  refine he.trans (Measure.pi_eq ?_)
  intro S hS
  have hc : MeasurableSet (Set.pi Set.univ S) := by
    rw [show Set.pi Set.univ S = ⋂ b, (fun x : Tape j => x b) ⁻¹' S b by
      ext x; simp [Set.mem_pi]]
    exact MeasurableSet.iInter fun b => (hS b).preimage (measurable_pi_apply b)
  have he' : m.splice W r j ⁻¹' Set.pi Set.univ S =
      S 0 ×ˢ (⋂ k ∈ Finset.univ, u k ⁻¹' S k.succ) := by
    ext z
    simp only [Set.mem_prod,Set.mem_preimage,Set.mem_iInter,Set.mem_pi,Set.mem_univ,
      Finset.mem_univ,forall_const]
    constructor
    · exact fun hz => ⟨hz 0,fun k => by simpa only [splice,Fin.cases_succ] using hz k.succ⟩
    · intro hz b
      induction b using Fin.cases with
      | zero => exact hz.1
      | succ k => simp only [splice,Fin.cases_succ]; exact hz.2 k
  rw [Measure.map_apply (m.measurable_splice W r j) hc,he',Measure.prod_prod,Fin.prod_univ_succ,
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hu) Finset.univ
      (fun k _ => hS k.succ)]
  refine congrArg (fun t => (P : Measure Ω).map (φ.sample W i.ε) (S 0) * t) ?_
  refine Finset.prod_congr rfl fun k _ => ?_
  have hm : μ.map (u k) = (P : Measure Ω).map (g k.succ) := by
    unfold u
    rw [← Measure.map_map (hg k.succ) (Seed.projection P k.val).measurable,
      (Seed.projection P k.val).map_eq]
  rw [← hm]
  exact (Measure.map_apply ((hg k.succ).comp (measurable_pi_apply k.val)) (hS k.succ)).symm

end Critical.Shield.Method
