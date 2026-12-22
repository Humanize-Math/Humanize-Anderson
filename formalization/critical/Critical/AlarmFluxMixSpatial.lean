import Critical.AlarmFluxMixBilinear
import Critical.AlarmSourcePoints

/-! Control a mixed relative kernel by the rms of the two centered
columns and spatial separation. Neither column needs an individual
pointwise smallness estimate. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Method Set Mass
open scoped ComplexConjugate ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {V U : Z → UnitTorusOperator}


variable {A B M K w E D α x : ℝ} {F G : Z → ℂ}

theorem square_int (h : CBound F K) : Integrable (fun z => ‖F z‖^2) μ := by
  refine ((h.product h).integrable (μ := μ)).norm.congr (.of_forall fun z => ?_)
  simp only [norm_mul,sq]

theorem column_product (h : CBound F K) (g : CBound G M) (ha : 0 < A) (hb : 0 < B)
    (hu : (∫ z, ‖F z‖^2 ∂μ) ≤ A^2) (hv : (∫ z, ‖G z‖^2 ∂μ) ≤ B^2) :
    ‖∫ z, F z * conj (G z) ∂μ‖ ≤ A*B := by
  have ht := (square_int h (μ := μ)).const_mul (B^2)
  have hs := (square_int g (μ := μ)).const_mul (A^2)
  apply le_of_mul_le_mul_left _ (show 0 < 2*A*B by positivity)
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans ?_
  rw [← integral_const_mul]
  have hi := ((h.product g.conjugate).integrable (μ := μ)).norm.const_mul (2*A*B)
  refine (integral_mono hi (ht.add hs) ?_).trans ?_
  · intro z
    simp only [Pi.add_apply,norm_mul,Complex.norm_conj]
    linarith only [sq_nonneg (B*‖F z‖-A*‖G z‖)]
  · simp only [Pi.add_apply]
    rw [integral_add ht hs,integral_const_mul,integral_const_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hu (sq_nonneg B))
      (mul_le_mul_of_nonneg_left hv (sq_nonneg A))).trans_eq (by ring)

def Rms (μ : Measure Z) (V : Z → UnitTorusOperator) (x H : ℝ) : Prop :=
  ∀ p : UnitTorus, (∫ z, ‖evaluation μ V x z p‖^2 ∂μ) ≤ (H/(Real.exp x)^2)^2

def InRange (μ : Measure Z) (V : Z → UnitTorusOperator) (x K E D α : ℝ) : Prop :=
  ColumnMix μ (evaluation μ V x) (K/(Real.exp x)^2) (E/(Real.exp x)^2) D α (Real.exp x)

theorem force_rms (p q : UnitTorus)
    (h : InRange μ V x K E D α) (g : InRange μ U x K E D α)
    (ha : 0 < A) (hb : 0 < B) (hu : Rms μ V x A) (hv : Rms μ U x B) :
    ‖twoForce μ V U x p q‖ ≤ (2*A*B)/(Real.exp x)^4 := by
  have h₁ := (h.size p).product (g.size q).conjugate
  have h₂ := (g.size p).product (h.size q).conjugate
  rw [twoForce,integral_add h₁.integrable h₂.integrable]
  have hA : 0 < A/(Real.exp x)^2 := by positivity
  have hB : 0 < B/(Real.exp x)^2 := by positivity
  exact (norm_add_le _ _).trans ((add_le_add
    (column_product (h.size p) (g.size q) hA hB (hu p) (hv q))
    (column_product (g.size p) (h.size q) hB hA (hv p) (hu q))).trans_eq (by ring))

theorem force_sum (p q : UnitTorus) (h : SymField V) (g : SymField U)
    (hh : InRange μ V x K E D α) (hg : InRange μ U x K E D α)
    (hs : InRange μ (V+U) x K E D α) :
    twoForce μ V U x p q = pairValue μ (evaluation μ (V+U) x) p q -
      pairValue μ (evaluation μ V x) p q - pairValue μ (evaluation μ U x) p q := by
  have hi := ((hs.size p).product (hs.size q).conjugate).integrable (μ := μ)
  have hj := ((hh.size p).product (hh.size q).conjugate).integrable (μ := μ)
  have hk := ((hg.size p).product (hg.size q).conjugate).integrable (μ := μ)
  rw [pairValue,pairValue,pairValue,← integral_sub hi hj]
  erw [← integral_sub (hi.sub hj) hk]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.sub_apply,evaluation,unitHeat,center_add μ h g,inner_add_right,map_add]
  ring

theorem force_far (p q : UnitTorus) (h : SymField V) (g : SymField U)
    (hh : InRange μ V x K E D α) (hg : InRange μ U x K E D α)
    (hs : InRange μ (V+U) x K E D α) (hd : D*Real.exp x ≤ dist p q) :
    ‖twoForce μ V U x p q‖ ≤ (9*K*E)/(Real.exp x)^4 * radial α (Real.exp x) (p-q) := by
  rw [force_sum p q h g hh hg hs,radial,dist_zero_right,← dist_eq_norm p q]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hs.pair_far p q hd) (hh.pair_far p q hd)))
    (hg.pair_far p q hd)).trans_eq (by ring))

end Critical.Shield.Alarm.OffBall.Source.Mark
