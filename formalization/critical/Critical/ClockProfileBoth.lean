import Critical.ClockProfileFixed

/-! The ten cosine measurements and the spatial pair mass control both interface increments. -/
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



open Shield.Alarm.Mass.Force
namespace Projection
variable {x : ℝ} (k : Grid 4)
local notation "w" => Real.exp x
local notation "Edge" => UnitTorus × UnitTorus


local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {V D' : Z → UnitTorusOperator} {H : RealAxis.HeatSymbol} [IsProbabilityMeasure μ]
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))


open Return.Difference

theorem trace_jump {f g : Grid 4 → ℝ} (hG : matrixCube G (1/8))
    (hg : 0 < Real.sqrt G.det) (hd : ∀ i j, |diff f i j-diff g i j| ≤ a) :
    |trace G f-trace G g| ≤ 4*a := by
  have ha := (abs_nonneg _).trans (hd 0 0)
  have he : G*(G⁻¹*(matrix f-matrix g)) = matrix f-matrix g := by
    rw [← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (Real.sqrt_pos.mp hg).ne'),Matrix.one_mul]
  have hw (i j : Fin 4) : |(matrix f-matrix g) i j| ≤ 2*a := by
    simp only [matrix,Matrix.sub_apply,Matrix.of_apply,Critical.Coordinates.extract]
    split
    · exact (hd i i).trans (by linarith only [ha])
    · rw [abs_le]
      constructor <;> linarith only [abs_le.mp (hd i i),abs_le.mp (hd j j),abs_le.mp (hd i j),ha]
  have ht := relative_size le_rfl hG he hw
  have hh := trace_cost_entry (V := G⁻¹*(matrix f-matrix g)) (Z := 0) (M := 2*(2*a))
    (by intro i j; simpa only [Matrix.zero_apply,sub_zero] using ht i j)
  rw [Matrix.trace_zero,sub_zero,Matrix.mul_sub,Matrix.trace_sub] at hh
  rw [trace,trace,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith only [hh]

variable {U E : Z → UnitTorusOperator}

theorem projected_trace (hG : matrixCube G (1/8)) (hg : 0 < Real.sqrt G.det)
    (h : Inputs V D' H x) (h' : Inputs U E H x)
    (hw : ∀ i j, (∫ z, ‖weighted x (direction i j)
      (fun y => tensor μ V x y-tensor μ U x y) z‖) ≤ a) :
    |trace G (mode μ V)-trace G (mode μ U)| ≤ 4*a := by
  refine trace_jump hG hg ?_
  intro i j
  change |projected μ V (direction i j)/unit-projected μ U (direction i j)/unit| ≤ _
  rw [← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le unit_range.1)]
  exact (div_le_self (abs_nonneg _) unit_range.1).trans
    ((weight_change (direction i j) h h').trans (hw i j))

theorem pair_charge (h : Inputs V D' H x) (h' : Inputs U E H x)
    (hh : (∫ z : Ends (Fin 2), ‖tensor μ V x z-tensor μ U x z‖) ≤ a) :
    |PairHeat.charge μ V-PairHeat.charge μ U| ≤ a := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  have hi := (PairHeat.pair_cont μ (PairHeat.limited h) x).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hj := (PairHeat.pair_cont μ (PairHeat.limited h') x).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,← PairHeat.pair_mass μ h,
    ← PairHeat.pair_mass μ h',← integral_sub hi hj]
  exact (norm_integral_le_integral_norm _).trans hh

end Projection

end Critical.TwoLoop.Physical
