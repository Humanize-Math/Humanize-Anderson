import PaperAlignment.ShapeAlarmCubicLocal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmCubicThin : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance instShapeAlarmCubicThinTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 725000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
open Tangent Gauge.Shot
open Outer.Residual
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "s₀" => (F.pinned r₀)
variable {y l R L K C J M τ σ ρ κ : ℝ} {E : Set (ℕ → Ω)}
  {x x' : UnitTorus} {f g : H}

namespace ShapeDrive
variable (d : ShapeDrive F r₀ w v l)


open Outer.Modulation Metric Gauge.Room
theorem excess_eq (j : ℕ) (z : ℕ → Ω) :
    d.excess j z = ∑ i ∈ Finset.range j, (s₀).update i
      (d.home.maskRate i z v (d.home.velocity v z (d.home.shapeJet φ ψ v l z) i)) := by
  induction j with
  | zero => simp [excess,Room.velocity]
  | succ i ih =>
    rw [excess,Room.velocity,Finset.sum_range_succ,← ih,excess]
    abel

theorem travel_velocity (z : ℕ → Ω) (hj : j ≤ F.grid.k)
    (hs : Real.sqrt (F.grid.t j) ≤ σ) :
    Travels (d.excess j z) σ := by
  intro u r f hf
  rw [excess_eq,ContinuousLinearMap.sum_apply]
  refine Finset.sum_induction _ (fun g => Inside g u (r+σ))
    (fun _ _ hg hg' => hg.add hg') ?_ ?_
  · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with x hx _
    exact hx
  · intro l hl
    have hu := (Real.sqrt_le_sqrt (F.grid.increasing (Finset.mem_range.mp hl) hj)).trans hs
    exact (insert_support (s₀) l _ hf).1.mono (add_le_add_left hu r)

theorem sparse_velocity (hj : j ≤ F.grid.k) (ha : d.home.Activation j τ) (hp : 0 ≤ τ)
    (hM : 0 < M) (hc : R + 2*σ < M * Real.sqrt (s₀).startTime)
    (hs : Real.sqrt (F.grid.t j) ≤ σ) (x : UnitTorus) :
    ∃ S : Set (ℕ → Ω), MeasurableSet S ∧ (ν₀).real S ≤ j*((2*M+1)^4*τ) ∧
      ∀ z ∉ S, ∀ f, Inside f x R → d.excess j z f = 0 := by
  classical
  let r l := Real.sqrt (F.grid.t (l+1))
  let p l := F.grid.tiles l
  let I₀ (l : ℕ) := Finset.univ.filter (fun i : Fin (p l).n => x ∈ ball ((p l).center i) (M*r l))
  let U (l : ℕ) := ⋃ i ∈ I₀ l, d.home.alarmCell l i
  have hm (l) : MeasurableSet (U l) := by
    refine MeasurableSet.biUnion (I₀ l).countable_toSet (fun i _ => ?_)
    exact m.readMask_meas W (segment φ ψ r₀.val r₀.property) d.home.data.i F.grid B d.home.data.c d.home.data.kinetic
      d.home.symbol (s₀).rolling_good.2.1.1 l i
  refine ⟨⋃ l ∈ Finset.range j, U l,MeasurableSet.biUnion (Finset.range j).countable_toSet
    (fun l _ => hm l),?_,?_⟩
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    rw [show (j:ℝ)*((2*M+1)^4*τ) = ∑ _ ∈ Finset.range j, (2*M+1)^4*τ by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]]
    refine Finset.sum_le_sum fun l hl => ?_
    have ht := (Finset.mem_range.mp hl).trans_le hj
    have hu : Real.sqrt (F.grid.t (l+1)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one,(F.grid.unit _ ht).trans_eq (one_pow _).symm⟩
    have hd : ((I₀ l).card:ℝ) ≤ (2*M+1)^4 := by
      have hh := (p l).overlap (Real.sqrt_pos.mpr (F.grid.pos (l+1))) hu hM x
      simp only [Set.indicator,Finset.sum_boole] at hh
      exact hh
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
      (fun i _ => show (ν₀).real (d.home.alarmCell l i) ≤ τ from ?_)).trans ?_)
    · rw [alarmCell,m.readMask_real]
      exact ha l (Finset.mem_range.mp hl) i
    · rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hd hp
  · intro z hz f hf
    rw [excess_eq,ContinuousLinearMap.sum_apply]
    refine Finset.sum_eq_zero fun l hl => (insert_support (s₀) l _ hf).2 ?_
    intro u hu
    refine d.home.silent l z v _ ((p l).label u) ?_ u rfl
    intro he
    apply hz
    refine Set.mem_biUnion hl (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩) he)
    have h₀ := Finset.mem_range.mp hl
    have hr : r l ≤ σ := (Real.sqrt_le_sqrt (F.grid.increasing h₀ hj)).trans hs
    have hr' : Real.sqrt (s₀).startTime ≤ r l := Real.sqrt_le_sqrt (F.grid.first _ (h₀.trans_le hj))
    have hx : dist u x ≤ R + r l := hu
    have hn : dist u ((p l).center ((p l).label u)) ≤ r l := (p l).near u
    rw [mem_ball]
    exact (dist_triangle x u _).trans_lt ((show dist x u + dist u ((p l).center ((p l).label u))
      ≤ R + 2*σ by linarith only [hx,hn,hr,dist_comm x u]).trans_lt
      (hc.trans_le (mul_le_mul_of_nonneg_left hr' hM.le)))

theorem excess_bound (hw : ∀ᶠ u in 𝓝 w, (s₀).Room u) (hj : j ≤ F.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ d.home.safe j →
     ‖d.excess j z‖ ≤ 2*(1+amplification m)^j*inputFee d.home v l z := by
  have hn := d.home.safe_meas hj
  have hh := d.home.safe_meas (Nat.zero_le _)
  filter_upwards [(ae_restrict_iff' hn).mp (shape_velocity_cap d.home hw v l d.fixed hj),
    (ae_restrict_iff' hh).mp (shape_velocity_cap d.home hw v l d.fixed (Nat.zero_le _))]
    with z hz ha hs
  have h₀ : z ∈ d.home.safe 0 := by
    intro h₀
    rcases h₀ with he|he
    · exact hs (Or.inl he)
    · simp at he
  have he := ha h₀
  rw [pow_zero,one_mul,Room.velocity] at he
  have hu : ‖d.home.shapeJet φ ψ v l z‖ ≤ (1+amplification m)^j * inputFee d.home v l z :=
    he.trans (le_mul_of_one_le_left (inputFee_nonneg d.home v l z)
    (one_le_pow₀ (le_add_of_nonneg_right (amplification_nonneg m))))
  rw [excess,two_mul,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hz hs) hu)

theorem thin_velocity (hw : ∀ᶠ u in 𝓝 w, (s₀).Room u) (hj : j < F.grid.k)
    (hy : y ∈ F.grid.arc j)
    (hE : MeasurableSet E) (he : E ⊆ d.home.safe j)
    (h : Frame (d.home.readTape hj.le hy) σ K C κ)
    (hs : σ ≤ 1) (hl : 8 ≤ L) (hp : 0 ≤ τ) (ha : d.home.Activation j τ)
    (hM : 0 < M) (hc : L*σ/4 + 2*σ < M * Real.sqrt (s₀).startTime)
    (hρ : 0 ≤ ρ) (hr : j*((2*M+1)^4*τ) ≤ ρ^2)
    (hJ : 0 ≤ J)
    (hn : ∀ᵐ z ∂(ν₀).restrict E,
      2*(1+amplification m)^j*(σ^2*inputFee d.home v l z) ≤ J) :
    Thin (Seed.product P) (d.home.readTape hj.le hy) (d.primary j)
      (d.velocity j E) σ K C κ J L ρ := by
  have ht : Real.sqrt (F.grid.t j) ≤ σ := Real.sqrt_le_iff.mpr ⟨h.lower.le,
    (F.grid.onArc hj.le hy).before.trans_eq h.time⟩
  have hh := d.velocity_eq hj.le hE he
  refine ⟨h,hs,hl,hJ,hρ,d.measured _ hE,?_,?_,?_⟩
  · filter_upwards [hh,d.excess_bound hw hj.le,(ae_restrict_iff' hE).mp hn]
      with z hz hz' hd
    by_cases h₀ : z ∈ E
    · rw [hz,indicator_of_mem h₀]
      refine (mul_le_mul_of_nonneg_left (hz' (he h₀)) (sq_nonneg _)).trans ?_
      exact le_trans (le_of_eq (by ring)) (hd h₀)
    rw [hz,indicator_of_not_mem h₀,norm_zero,mul_zero]
    exact hJ
  · filter_upwards [hh] with z hz
    by_cases h₀ : z ∈ E
    · rw [hz,indicator_of_mem h₀]
      exact d.travel_velocity z hj.le ht
    rw [hz,indicator_of_not_mem h₀]
    intro x r f _
    rw [ContinuousLinearMap.zero_apply]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with y hy _
    exact hy
  intro x
  obtain ⟨S,hS,hp',h₀⟩ := d.sparse_velocity hj.le ha hp hM hc ht x
  refine ⟨S,hS,hp'.trans hr,?_⟩
  filter_upwards [hh] with z hz hu f hf
  by_cases hk : z ∈ E
  · rw [hz,indicator_of_mem hk]
    exact h₀ z hu f hf
  rw [hz,indicator_of_not_mem hk,ContinuousLinearMap.zero_apply]

end ShapeDrive
end ShapeGauges
end Critical.Shield.Method.Vary
end
