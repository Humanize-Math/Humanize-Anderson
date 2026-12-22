import Critical.ScoreNoiseDecode
import Critical.MaskAuxMesh

/-!
# Simultaneous recovery on a physical mesh

The physical tape reserves coordinate zero for the initial field, whereas
the conditional auxiliary tape starts at zero. A finite cyclic permutation
of the independent samples identifies the two exceptional probabilities.
-/
noncomputable section
namespace Critical.ScoreNoise
open PAM4D FixedMass MeasureTheory ProbabilityTheory Filter Shield Set Real TopologicalSpace
open scoped FixedMass NNReal ENNReal ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
set_option maxHeartbeats 550000

private theorem rotate (n : ℕ) :
    ∃ e : Equiv.Perm ℕ, (∀ j < n, e j = j+1) ∧ (∀ j > n, e j = j) := by
  induction n with
  | zero => exact ⟨Equiv.refl _,fun _ hj => (Nat.not_lt_zero _ hj).elim,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨e,he,hu⟩ := ih
    refine ⟨(Equiv.swap n (n+1)).trans e,?_,?_⟩
    · intro j hj
      rw [Equiv.trans_apply]
      by_cases h : j = n
      · rw [h,Equiv.swap_apply_left,hu _ (by omega)]
      rw [Equiv.swap_apply_of_ne_of_ne h (by omega)]
      exact he _ (by omega)
    · intro j hj
      rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      exact hu j (by omega)

variable {T : Type} [MeasurableSpace T] {P : ProbabilityMeasure T}

private theorem rearrange (P : ProbabilityMeasure T) (v : ℝ≥0) (n : ℕ) :
    ∃ F : Space T → ℕ → T,
      MeasurePreserving F (Protocol.base P v) (Seed.product P : Measure (ℕ → T)) ∧
      ∀ z j, j < n → F z (j+1) = z.1 j := by
  obtain ⟨e,he,_⟩ := rotate n
  let g := MeasurableEquiv.piCongrLeft (fun _ : ℕ => T) e
  have hg : MeasurePreserving g (Seed.product P : Measure (ℕ → T))
      (Seed.product P : Measure (ℕ → T)) :=
    ⟨g.measurable, Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => (P : Measure T)) e⟩
  have hf : MeasurePreserving Prod.fst (Protocol.base P v) (Seed.product P : Measure (ℕ → T)) := by
    refine ⟨measurable_fst,?_⟩
    rw [Protocol.base,Measure.map_fst_prod,measure_univ,one_smul]
  refine ⟨g ∘ Prod.fst,hg.comp hf,fun z j hj => ?_⟩
  rw [← he j hj]
  exact MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => T) z.1 j

namespace Program
variable {q : Parameters} {n : ℕ} (d : Program q ℕ n)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure T))

def bad : Set (Space T) := ⋃ j : Fin n, {z | 1/16 < ‖d.noise W j j.isLt z‖}

theorem measurable_noise (j : ℕ) (hj : j < n) : Measurable (d.noise W j hj) := by
  apply Shield.measurable_field
  intro y
  exact measurable_const.mul (Complex.continuous_re.measurable.comp
    ((continuous_eval_const y).measurable.comp
      ((d.ρ.φ.measurable_sample W _).comp ((measurable_pi_apply j).comp measurable_fst))))

theorem measurable_bad : MeasurableSet (d.bad W) :=
  MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (d.measurable_noise W j j.isLt).norm

theorem recovery (hd : d.points = denseSeq UnitTorus) (v : ℝ≥0) :
    ∀ᵐ z ∂Protocol.base P v, z ∉ d.bad W → ∀ j (hj : j < n),
      d.mask j hj (d.protocol.displaced W (j+1) z).1 =
        (d.stages j hj).signal.mask d.ρ (d.stages j hj).sqrt_pos
          (fun _ => d.noise W j hj z) (d.protocol.displaced W j z) := by
  filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr
    (fun hj => d.mask_ae W hd v j hj))] with z hz
  intro he j hj
  apply hz j hj
  exact le_of_not_gt fun h => he (mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩)

variable {β N τ L B : ℝ} {s : Seed.Setup β}

theorem bad_le (v : ℝ≥0) (r : Seed.Mesh s N τ) (u : Program q ℕ n) (hn : n ≤ r.k)
    (ht : ∀ j hj, (u.stages j hj).t = r.t (j+1)) :
    (Protocol.base P v).real (u.bad W) ≤
      (Seed.product P : Measure (ℕ → T)).real (auxBad u.ρ.φ W r q.N) := by
  obtain ⟨F,hF,hj⟩ := rearrange P v n
  have he (j : Fin n) :
      ∀ᵐ z ∂Protocol.base P v, u.noise W j j.isLt z =
        aux u.ρ.φ W j q.N (Real.sqrt (r.t (j+1))) (F z) := by
    have hp : 0 < Real.sqrt (r.t (j+1)) := by
      rw [← ht j j.isLt]
      exact (u.stages j j.isLt).sqrt_pos
    filter_upwards [hF.quasiMeasurePreserving.ae (Seed.copy_sample W u.ρ.φ (j+1) hp)]
      with z hz
    change u.ρ.φ.sample (Seed.copy W (j+1)) (Real.sqrt (r.t (j+1))) (F z) =
      u.ρ.φ.sample W (Real.sqrt (r.t (j+1))) (F z (j+1)) at hz
    rw [hj z j j.isLt] at hz
    ext y
    rw [aux_apply,hz,Real.sq_sqrt (by rw [← ht j j.isLt]; exact (u.stages j j.isLt).positive.le)]
    change q.N⁻¹*(u.stages j j.isLt).t*
      (u.ρ.φ.sample W (Real.sqrt (u.stages j j.isLt).t) (z.1 j) y).re = _
    rw [ht]
  rw [← hF.measureReal_preimage (auxBad_measurable u.ρ.φ W r q.N).nullMeasurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ae_all_iff.mpr he] with z hz
  intro h
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
  change 1/16 < ‖u.noise W j j.isLt z‖ at hj
  rw [hz] at hj
  exact Set.mem_iUnion.mpr ⟨⟨j,j.isLt.trans_le hn⟩,hj⟩

theorem bad_tail (ρ : Density) (s : Seed.Setup β) (hl : 0 ≤ L) (hb : 0 < B) (K : ℝ) :
    ∀ᶠ N in atTop, ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
      ∀ (r : Seed.Mesh s N (Seed.micro L B i)) (q : Parameters) (n : ℕ) (u : Program q ℕ n), n ≤ r.k →
      u.ρ = ρ → q.N = ⌊i.length⌋₊ → (∀ j hj, (u.stages j hj).t = r.t (j+1)) →
      ∀ v : ℝ≥0, (Protocol.base P v).real (u.bad W) ≤ Real.exp (-K*N) := by
  filter_upwards [aux_mesh_tail ρ.φ W s hl hb K] with N hN
  intro i hi hu r q n u hn hρ hq ht v
  refine (bad_le W v r u hn ht).trans ?_
  rw [hρ,hq]
  exact (hN i hi hu r).1

end Program
end Critical.ScoreNoise
