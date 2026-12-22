import Critical.AnnulusBallCoin
import Critical.AlarmMassClip

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Critical.Sampling Tangent.Cylindrical
open scoped FixedMass Topology InnerProductSpace
local instance annularCoinRebuildInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (j : ℕ)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def coinFrom (f : FieldSample) := distFn (gaussianReal 0 1) (∫ x, (f x).re)

theorem coinFrom_meas : Measurable coinFrom := by
  let G (q : FieldSample × UnitTorus) := (q.1 q.2).re
  have h : Continuous G := by unfold G; fun_prop
  exact (distFn _).mono.measurable.comp
    h.measurable.stronglyMeasurable.integral_prod_right'.measurable

theorem entry_coin :
    MeasurePreserving (coinFrom ∘ m.entry W φ i r (j+2)) (supply P) coin := by
  have hm := m.entry_measurable W φ i r (j+2)
  have he := ae_integral_mollified_actual_noise_eq_constant W m.d.φ
    (Real.sqrt_pos.mpr (r.pos (j+2)))
  let F (f : FieldSample) := ∫ x, (f x).re
  have hF : Measurable F := by
    have hh : Continuous (fun q : FieldSample × UnitTorus => (q.1 q.2).re) := by fun_prop
    exact hh.measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hc : ‖torusConstantNoiseTest 1‖ = 1 := by
    have h := torusConstantNoiseTest_inner_self (L:=1)
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (torusConstantNoiseTest 1)]
  have hs : MeasurePreserving (F ∘ m.entry W φ i r (j+2)) (supply P)
      (gaussianReal 0 1) := by
    refine ⟨hF.comp hm,?_⟩
    rw [←Measure.map_map hF hm,m.entry_law_succ W φ i r (j+1),
      Measure.map_map hF (m.d.φ.measurable_sample _ _)]
    exact (Measure.map_congr he).trans
      ((whiteNoise_eval_unitLaw W _ hc).trans uvNormalMeasure_eq_gaussian)
  letI : NoAtoms (gaussianReal 0 1) := by
    rw [← uvNormalMeasure_eq_gaussian]
    exact normalMeasure_noAtoms
  exact (coin_draw _).comp hs

theorem independent_coin :
    IndepFun (m.data W φ i r j) (coinFrom ∘ m.entry W φ i r (j+2)) (supply P) := by
  let I := Fin (j+1+2)
  let a : I := ⟨j+2,by omega⟩
  let U := Finset.univ.erase a
  let V := ({a} : Finset I)
  have hd : Disjoint U V := Finset.disjoint_singleton_right.mpr (by simp [U])
  let ix (b : Fin (j+2)) : U := ⟨⟨b.val,by omega⟩,
    Finset.mem_erase.mpr ⟨fun h => by have he : b.val = j+2 := congrArg Fin.val h; omega,
      Finset.mem_univ _⟩⟩
  let y : V := ⟨a,Finset.mem_singleton_self _⟩
  let f (z : U → FieldSample) : Tape j := fun b => z (ix b)
  have hf : Measurable f := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  let g (z : V → FieldSample) := coinFrom (z y)
  have hg : Measurable g := coinFrom_meas.comp (measurable_pi_apply _)
  have hh := iIndepFun.indepFun_finset U V hd (m.independent_entries W φ i r (j+1))
    (fun b => m.entry_measurable W φ i r b.val)
  exact hh.comp hf hg


variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- Every event on the original sequence can be carried to the augmented
space, jointly with the full observed tape up to any specified level. -/
theorem source_rebuild :
    ∃ F : Space Ω → (ℕ → Ω), MeasurePreserving F (supply P) ν₀ ∧
      ∀ᵐ u ∂supply P, ∀ k ≤ j,
        m.data W φ i r k (restore W (F u)) = m.data W φ i r k u := by
  let d := m.data W φ i r j
  let T := d ∘ restore W
  have hd : Measurable d := m.data_measurable W φ i r j
  have ht := hd.comp (restore_measurable W)
  let a := Rebuild.create ν₀ ht
  let g := coinFrom ∘ m.entry W φ i r (j+2)
  let f (z : Space Ω) := (d z,g z)
  have hg := m.entry_coin W φ i r j
  have hf : MeasurePreserving f (supply P) (((ν₀).map T).prod coin) := by
    refine ⟨hd.prodMk hg.measurable,?_⟩
    rw [show (ν₀).map T = (supply P).map d from m.restore_law W φ i r j,
      ←hg.map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map hd.aemeasurable
      hg.measurable.aemeasurable).mp (m.independent_coin W φ i r j)
  refine ⟨a.restore ∘ f,a.law.comp hf,?_⟩
  filter_upwards [hf.quasiMeasurePreserving.ae a.value] with u hu
  intro k hk
  funext b
  exact congrFun hu (Fin.castLE (Nat.add_le_add_right hk 2) b)

end Critical.Shield.Method

