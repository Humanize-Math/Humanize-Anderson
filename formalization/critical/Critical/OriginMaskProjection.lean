import Critical.OriginMaskForm

/-! Locality of the thermal factors on either side of the
changing mask. This is the actual compactly cut-off heat operator. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
open Alarm Alarm.Mass Set

variable {σ κ n : ℝ} {x : UnitTorus}

def cutHeat (ht : 0 < t) (hn : 0 < n) :=
  Screen.CutHeat.operator (div_pos ht (sq_pos_of_pos hn))
    (Seed.χ_measurable t) (Seed.χ_range t)

theorem cutHeat_contract (ht : 0 < t) (hn : 0 < n) : ‖cutHeat ht hn‖ ≤ 1 :=
  (Screen.CutHeat.of_radius (div_pos ht (sq_pos_of_pos hn))
    (by positivity : 0 < Real.sqrt t/20) (Seed.χ_measurable t) (Seed.χ_range t)
      (Seed.χ_inner ht)).contract

theorem cutHeat_project (ht : 0 < t) (hn : 0 < n) (hr : Real.sqrt t ≤ σ)
    (b : Cover (Real.sqrt t)) (i : Fin b.n) (f : H) :
    ‖cellMap b i (cutHeat ht hn) f‖ ≤ ballNorm (b.center i) (2*σ) f := by
  let T := cutHeat ht hn
  let B : Screen.Change t := ⟨_,div_pos ht (sq_pos_of_pos hn),T,_,
    Screen.multiplication_mask 0 (fun _ => ⟨le_rfl,zero_le_one⟩),24,le_rfl⟩
  let h : Screen.Truncated B n := ⟨rfl,_,Seed.χ_measurable _,Seed.χ_range _,
    Seed.χ_inner ht,Seed.χ_outer ht,rfl⟩
  let x := b.center i
  let S := testing (2*σ) x
  let u := restrictedTorusL2 S measurableSet_closedBall f
  have he : ⇑u =ᵐ[(volume : Measure UnitTorus)] S.indicator f :=
    by unfold u; exact MemLp.coeFn_toLp _
  have hs : Screen.Spread T Sᶜ (site b i)ᶜ := h.spread measurableSet_closedBall.compl
    (site_meas b i).compl (by
      intro z hz y hy
      have hz' : dist z x ≤ Real.sqrt t := site_radius b i (not_not.mp hz)
      have hy' : 2*σ < dist y x := lt_of_not_ge hy
      linarith only [dist_triangle y z x,dist_comm z y,hz',hy',hr,Real.sqrt_nonneg t])
  have hv := hs.vanish (f-u) (by
    filter_upwards [he,Lp.coeFn_sub f u] with z hz ht' hx
    rw [ht',Pi.sub_apply,hz,indicator_of_mem (not_not.mp hx),sub_self])
  let A := cellMap b i T
  have ha : A (f-u) = 0 := by
    apply Lp.ext
    filter_upwards [slice_ae b i (T (f-u)),hv,Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)]
      with z hz hz' h₀
    change (slice b i (T (f-u))) z = (0:H) z
    rw [h₀,hz]
    change (site b i).indicator ⇑(T (f-u)) z = 0
    by_cases h' : z ∈ site b i
    · rw [indicator_of_mem h',hz' (not_not.mpr h')]
    · rw [indicator_of_not_mem h']
  rw [map_sub,sub_eq_zero] at ha
  change ‖A f‖ ≤ ‖u‖
  rw [ha]
  exact (slice_norm b i (T u)).trans ((T.le_opNorm u).trans
    (mul_le_of_le_one_left (norm_nonneg _) (cutHeat_contract ht hn)))

theorem planeLimit_of_medium {σ : ℝ} (hs : 0 < σ) (hu : σ ≤ 1) (hk : 0 < κ)
    (ht : 0 < t) (hn : 0 < n) (hr : Real.sqrt t ≤ σ)
    (b : Cover (Real.sqrt t)) (i : Fin b.n)
    {d : Kinetic} {c : RealAxis.HeatSymbol} {η : ℝ} (hd : 0 < η)
    {p : Medium c d (σ^2) η} (hp : p.Transfer σ κ) (z : Z)
    (he : p.step.R = a.G z) :
    planeLimit a z (cellMap b i (cutHeat ht hn)) (b.center i) σ (volumeGreen η κ) := by
  intro D hD f hf
  rw [← he]
  exact (cutHeat_project ht hn hr b i _).trans (hf.inverse hs hu hD hd hk hp)

end Critical.Shield.Method.Vary.Gauge.Shot
