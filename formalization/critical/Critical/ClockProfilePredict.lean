import Critical.ClockProfileProduct

/-! Product term of the dispersion derivative by a direct heat-symbol computation. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}




open Return.Difference


variable {t : ℝ}

def amplitude (r : v.Retained) (j : ℕ) (t : ℝ) :=
  radiusTime t*Real.exp (-(radiusTime t))*M r j 0 t

theorem symbol_zero : matrixSymbol G 0 = 1 := by
  simp [matrixSymbol,matrixForm,periodicFrequency,gridPoint]

theorem symbol_even (k : Grid 4) : matrixSymbol G (-k) = matrixSymbol G k := by
  exact congrArg (fun x => 1+x) (neg_injective (bowl_even (G:=G) k))

theorem amplitude_eq (ha : v.p.a.ω = matrixSymbol G) (hb : 0 < B r j G t) :
    amplitude r j t = α r j G t * B r j G t := by
  simp only [amplitude,α,Mass.factor,ha,symbol_zero,freeHeatSymbol,mul_one]
  field_simp
  ring

theorem predict (ha : v.p.a.ω = matrixSymbol G) (hg : 0 < Real.sqrt G.det)
    (hG : matrixCube G (1/8)) (hs : ∀ i j, G i j=G j i)
    (ht : radiusTime t ≤ 1/2) (hm : |amplitude r j t| ≤ 1)
    (he : ∀ k, M r j (-k) t = M r j k t)
    (hh : ∀ i l, |M r j 0 t - M r j (direction i l) t| ≤ 1) :
    |trace G (fun k => meanProduct r j k t) -
      (2*(amplitude r j t)^2 + 4*amplitude r j t*T r j G t)| ≤ 4*(81000*radiusTime t) := by
  unfold T
  rw [← predictor_trace hs hg]
  apply Projection.trace_jump hG hg
  intro i l
  obtain ⟨hl,hu⟩ := hG.elliptic (periodicFrequency 1 (direction i l))
  have h₀ : 0 ≤ squareSum (periodicFrequency 1 (direction i l)) := by
    unfold squareSum
    positivity
  have hp := mean_product_error (Mass.pos t) ht
    ((div_nonneg h₀ (by norm_num : (0:ℝ) ≤ 2)).trans hl) (by linarith only [hu,direction_bound i l]) hm
    (hh i l) (y:=M r j 0 t) rfl
  rw [sub_sub_cancel] at hp
  simp only [diff,meanProduct,multiplier,ha,symbol_even,predictor,bowl_even,bowl_zero,
    he,add_self_div_two,← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le unit_range.1)]
  refine (div_le_self (abs_nonneg _) unit_range.1).trans ?_
  simp only [freeHeatSymbol,symbol_zero,mul_one,neg_mul]
  simp only [matrixSymbol,bowl]
  convert hp using 2
  ring

end Critical.TwoLoop.Physical
