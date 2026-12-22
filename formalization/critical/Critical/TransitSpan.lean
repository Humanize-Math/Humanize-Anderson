import Critical.TransitTurns
import Critical.TransitSeek

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitSpanInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  (scope : Alarm.Course (Space Ω) m → Prop)

/-- Testing the two ends of the interval automatically tests every
intermediate open segment, excluding the common vertex. -/
def ProbedAround {N : ℝ} (p : Record.Point N q.L) (l : ℕ) (t ρ S a : ℝ) (f : ℕ) : Prop :=
  q.Probed φ W d B s m mesh scope p l (p.c-t) ρ S a f ∧
  q.Probed φ W d B s m mesh scope p l (p.c+t) ρ S a f

variable {q φ W d B s m mesh scope} {N t x y ρ S a : ℝ} {p : Record.Point N q.L} {l f : ℕ}

theorem Probed.restrict (h : q.Probed φ W d B s m mesh scope p l x ρ S a f)
    (hy : uIoo y p.c ⊆ uIoo x p.c) : q.Probed φ W d B s m mesh scope p l y ρ S a f := by
  intro hr hn
  obtain ⟨hb,hc⟩ := h hr hn
  exact ⟨fun c h => hb c (hy h),hc.mono fun c h h' => h (hy h')⟩

theorem ProbedAround.at_mass (h : q.ProbedAround φ W d B s m mesh scope p l t ρ S a f)
    (hx : |x-p.c| ≤ t) : q.Probed φ W d B s m mesh scope p l x ρ S a f := by
  have ht := (abs_nonneg _).trans hx
  rcases le_total x p.c with hc|hc
  · apply h.1.restrict
    rw [uIoo_of_le hc,uIoo_of_le (sub_le_self _ ht)]
    apply Ioo_subset_Ioo _ le_rfl
    linarith only [(abs_le.mp hx).1]
  apply h.2.restrict
  rw [uIoo_of_ge hc,uIoo_of_ge (le_add_of_nonneg_right ht)]
  apply Ioo_subset_Ioo le_rfl
  linarith only [(abs_le.mp hx).2]

theorem MassSlope.displacement {F : ℝ → ℝ} {r α c u : ℝ}
    (h : MassSlope F r N α u c) (hr : 0 < r) (hN : 0 < N) (ha : α ≤ 1/2)
    (hy : |F c-F u| ≤ (N/r)^(1/4:ℝ)*t/2) : |u-c| ≤ t := by
  let J := (N/r)^(1/4:ℝ)
  have hJ : 0 < J := Real.rpow_pos_of_pos (div_pos hN hr) _
  have hs := (h.exchange.secant hr hN).trans
    (mul_le_mul_of_nonneg_right ha (mul_nonneg hJ.le (abs_nonneg _)))
  have hh : J*|u-c| ≤ |F c-F u| + |F c-F u-J*(u-c)| := by
    have hh := abs_sub_le (0:ℝ) (F c-F u) (J*(u-c))
    rw [zero_sub,zero_sub,abs_neg,abs_neg,abs_mul,abs_of_pos hJ] at hh
    exact hh
  apply le_of_mul_le_mul_left _ hJ
  dsimp only [J] at *
  linarith only [hs,hy,hh]

end Critical.Trajectory.Chart
