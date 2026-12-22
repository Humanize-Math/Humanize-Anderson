import Critical.ShortRunSpill

/-! No change in the potential between the two observations on
vectors supported in the small ball. The support statement is uniform
over all intermediate grid times and all L² inputs. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter Readout
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

variable {β N τ n w : ℝ} {s : Setup β} {r : Mesh s N τ} {k l : ℕ}
    {Z : Type} [MeasurableSpace Z] {μ : Measure Z}


def shortBall (N w : ℝ) := Metric.closedBall (0:UnitTorus) (24*(N^4*w))
def outerBall (N w : ℝ) := Metric.closedBall (0:UnitTorus) (48*(N^4*w))

theorem short_separation (hN : 1 ≤ N) (hw : 0 < w) (hl : l < r.k)
    (hu : r.t l ≤ (N^(1/50:ℝ)*w)^2) {i : ℕ} (hi : i < l) :
    ∀ x ∉ outerBall N w, ∀ u ∈ shortBall N w, Real.sqrt (r.t (i+1))/10 ≤ dist x u := by
  intro x hx u hu'
  have hn := zero_lt_one.trans_le hN
  have ht := Real.sqrt_le_iff.mpr ⟨by positivity, (r.increasing hi hl.le).trans hu⟩
  have hp : N^(1/50:ℝ) ≤ N^4 := by
    refine (Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (1/50:ℝ) ≤ 4)).trans_eq ?_
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast N 4
  have hx' : 48*(N^4*w) < dist x 0 := lt_of_not_ge hx
  have hu'' : dist u 0 ≤ 24*(N^4*w) := hu'
  linarith only [ht,hx',hu'',mul_le_mul_of_nonneg_right hp hw.le,dist_triangle x u 0,
    Real.sqrt_nonneg (r.t (i+1))]

theorem short_silent (p : Paint Z) (d : Sample Z) (hn : 0 < n) {ω : Z}
    (ho : ω ∉ shortSpill μ r p k l w) {i : ℕ} (hk : k ≤ i) (hl : i < l)
    (v : UnitTorusL2) (hv : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ outerBall N w → v x = 0) :
    ((p.flow r hn).layer d i).K (fun _ => true) ω v = 0 := by
  have h₀ (y : UnitTorus) (hy : y ∈ outerBall N w) : p.m i ω y = 0 := by
    by_contra he
    apply ho
    apply subset_toMeasurable
    refine ⟨i,Finset.mem_Ico.mpr ⟨hk,hl⟩,(r.tiles i).label y,?_,
      (p.active_iff r i _ ω).mpr ⟨y,rfl,he⟩⟩
    have hu : dist y 0 ≤ 48*(N^4*w) := hy
    have hi : dist y ((r.tiles i).center ((r.tiles i).label y)) ≤
        Real.sqrt (r.t (i+1)) := (r.tiles i).near y
    linarith only [hu,hi,dist_comm (0:UnitTorus) y,Real.sqrt_nonneg (r.t (i+1)),
      dist_triangle (0:UnitTorus) y ((r.tiles i).center ((r.tiles i).label y))]
  have hf : ((p.flow r hn).layer d i).K (fun _ => true) ω = Screen.multiplication (p.m i ω) :=
    p.full r hn d i ω
  rw [hf]
  apply Lp.ext
  have he : ⇑(0 : UnitTorusL2) =ᵐ[(volume : Measure UnitTorus)] 0 :=
    Lp.coeFn_zero ℂ 2 volume
  have hc : ∀ᵐ y ∂(volume : Measure UnitTorus),
      Screen.multiplication (p.m i ω) v y = (p.m i ω y:ℂ) * v y :=
    torusMultiplication_coe ⟨_,Complex.continuous_ofReal.comp (p.m i ω).continuous⟩ _
  filter_upwards [hv,hc,he] with y hy hh hz
  rw [hh,hz]
  change (p.m i ω y:ℂ) * v y = 0
  by_cases h : y ∈ outerBall N w
  · rw [h₀ y h,Complex.ofReal_zero,zero_mul]
  · rw [hy h,mul_zero]

end Critical.Shield.Alarm
