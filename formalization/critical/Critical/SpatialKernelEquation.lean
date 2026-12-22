import Critical.SpatialKernelHalf

/-! When there are no surviving corrections and the exterior
profile vanishes, the current resolvent satisfies the free weak
equation. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 150000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {α : ℕ → ℝ} {U Y : ℕ → Set (Space Ω)}

variable {z : ℕ → Space Ω} {r : Series v z} {f : EuclideanRealL2}

theorem Silent.cost {a : TestingScale (windows v z)} {raw : Bool}
    (h : Silent v z) (hr : ∀ n, (v n).p.Origin Wn φ L B) (b : Sparse Wn v z)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hm : r.Mobile 0 a raw) (f : EuclideanRealL2) (k : RareWeakPDETest) (i : ℕ) :
    Tendsto (r.cost 0 f a raw k i) rareIteratedLimit (𝓝 0) := by
  let C := Real.sqrt q.setup.M / (shrink q*shrink q^(0+i))
  have he := (h.vanish hr b hj hm k (0+i)).norm.mul_const
    (C*((10*q.setup.δ)⁻¹*‖f‖))
  rw [norm_zero,zero_mul] at he
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) he)
  rw [r.cost_half 0 f a raw hr b]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (((v p.2).half Wn (b.regular p.2) (z p.2) (0+i)).le_of_opNorm_le
    ((v p.2).half_norm _ _ _) _).trans (mul_le_mul_of_nonneg_left (r.bound _ _ _)
      (div_nonneg (Real.sqrt_nonneg _) (by have := shrink_pos q; positivity)))

private theorem scalar_finish {u w f : ℝ} {D L B V F E : ℕ × ℕ → ℝ}
    (hD : Tendsto D rareIteratedLimit (𝓝 u)) (hL : Tendsto L rareIteratedLimit (𝓝 w))
    (hB : Tendsto B rareIteratedLimit (𝓝 0)) (hV : Tendsto V rareIteratedLimit (𝓝 0))
    (hF : Tendsto F rareIteratedLimit (𝓝 f)) (hE : Tendsto E rareIteratedLimit (𝓝 0))
    (he : ∀ p, D p + L p = F p - B p + V p + E p) :
    u+w=f := by
  have ha := ((hF.sub hB).add hV).add hE
  have hh := tendsto_nhds_unique ((hD.add hL).congr' (.of_forall he)) ha
  linarith only [hh]

set_option maxHeartbeats 550000 in
theorem Silent.test {a : TestingScale (windows v z)} {raw : Bool}
    (h : Silent v z) (hr : ∀ n, (v n).p.Origin Wn φ L B) (b : Sparse Wn v z)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (hg : Matrices v)
    (hm : r.Moving 0 f a raw 0) (k : RareWeakPDETest) :
    ⟪k.negativeLaplacianAsLp,r.R 0 f⟫_ℝ +
      ⟪k.asLp,rareEuclideanCorrection zero_lt_one (r.R 0 f)⟫_ℝ = ⟪k.asLp,f⟫_ℝ := by
  have hp := hm.potential k
  have he : (∫ y, (0:EuclideanRealL2) y*k.value y*(r.R 0 f) y) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Coordinates 4))] with y hy
    rw [hy,Pi.zero_apply,zero_mul,zero_mul]
  rw [he] at hp
  have hc := dominated_cells (g := fun _ => 0) (h.cost hr b hj hm.toMobile f k) (hm.bound k)
  rw [tsum_zero] at hc
  refine scalar_finish (r.test_kinetic hg a 0 f k)
    (r.test_correction hg a 0 f k zero_lt_one r.current)
    hc hp (a.forcing k f) (hm.defect k) ?_
  intro p
  exact (r.track p.2).test 0 p.1 f raw (hr p.2) (a.test k p)

theorem Silent.equation (h : Silent v z)
    (hr : ∀ n, (v n).p.Origin Wn φ L B) (b : Sparse Wn v z)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (hg : Matrices v)
    (hm : r.Moved 0 f 0) (k : RareWeakPDETest) :
    ⟪k.negativeLaplacianAsLp,r.R 0 f⟫_ℝ +
      ⟪k.asLp,rareEuclideanCorrection zero_lt_one (r.R 0 f)⟫_ℝ = ⟪k.asLp,f⟫_ℝ := by
  obtain ⟨ρ,hρ,_,_,⟨a⟩⟩ := hm
  exact (h.sub hρ).test (fun n => hr (ρ n)) (b.sub hρ)
    (hj.comp hρ.tendsto_atTop) (hg.sub hρ) a k
end Critical.Shield.Spatial
