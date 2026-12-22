import PaperAlignment.FixedAt
import PaperAlignment.FixedVariance
import PaperAlignment.FixedRays

/-! The two measured coordinates for a common fixed matrix, including
the nonlinear variance. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot (-N/100)) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime (-N/100)

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}

variable (hmatrix : ∀ᶠ u in 𝓝 w, Allows β u x₀)
variable {ε : ℝ}

private theorem compare_modes {f a : Grid 4 → ℝ} {Y : ℝ}
    (hd : ∀ k, lowProbe k → |f k - a k| ≤ Y) (l r : Fin 4) :
    |TwoLoop.Physical.diff f l r - TwoLoop.Physical.diff a l r| ≤ 2*Y := by
  simp only [TwoLoop.Physical.diff,← sub_div,abs_div]
  refine le_trans (div_le_self (abs_nonneg _) (Difference.unit_range.1.trans
    (le_abs_self _))) ?_
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (hd 0 (Or.inl rfl)),
    abs_le.mp (hd _ (Or.inr ⟨l,r,Or.inl rfl⟩)),abs_le.mp (hd _ (Or.inr ⟨l,r,Or.inr rfl⟩))]

include b hmatrix in
theorem fixed_screen_differences (ha : N ≤ A) (hl : A < -w.1) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (he : 0 ≤ ε)
    (hr : (ν₀).real (h.safe (g.grid.firstFace (-N/100)))ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hs : p.AtReference h hx₀ v ε) :
    let E := ε+4*Real.exp (-A)
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      (∀ i j, |g.frozenMatrix N (w+t • v) x₀ i j - g.frozenMatrix N w x₀ i j| ≤
        4*E*t) ∧ |g.frozenVar N (w+t • v) x₀ - g.frozenVar N w x₀| ≤ 3*E*t := by
  intro E
  have ht : Tendsto (fun u:ℝ => w+u • v) (𝓝 0) (𝓝 w) := by
    simpa using (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun u:ℝ => w+u • v)).tendsto 0
  have hn : ∀ᶠ u in 𝓝 w, A ≤ -u.1 :=
    continuous_fst.neg.continuousAt.eventually (le_mem_nhds hl)
  let H := fun t k => |(∫ z, p.atMatrix x₀ k (w+t • v) z ∂ν₀) -
      (∫ z, p.atMatrix x₀ k w z ∂ν₀)| ≤ E*t
  have hh (k) (hk : lowProbe k) : ∀ᶠ t in 𝓝[>] (0:ℝ), H t k :=
    p.fixed_screen_means h b hx₀ hmatrix ha hw hv hk hr hs
  have hmean : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ k, lowProbe k → H t k := by
    have h₁ : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i j, H u (Difference.direction i j) ∧
        H u (-Difference.direction i j) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
        (hh _ (Or.inr ⟨i,j,Or.inl rfl⟩)).and (hh _ (Or.inr ⟨i,j,Or.inr rfl⟩))
    filter_upwards [hh 0 (Or.inl rfl),h₁] with u hu hf
    rintro k (rfl | ⟨i,j,hk|hk⟩)
    · exact hu
    · rw [hk];exact (hf i j).1
    · rw [hk];exact (hf i j).2
  
  obtain ⟨C,hC,hb⟩ := p.matrix_second h
  let a := (refSum t₀ (kinetic x₀) 0)^2
  have hvar : ∀ᶠ t in 𝓝[>] (0:ℝ), |variance (p.atMatrix x₀ 0 (w+t • v)) ν₀ -
      variance (p.atMatrix x₀ 0 w) ν₀| ≤ 3*E*t := by
    refine fixed_variance (C:=a^2*C*‖v‖^2) (Y:=fun t => p.atMatrix x₀ 0 (w+t • v))
      (p.atMatrix_lp h hx₀ 0) (show 0 < E by unfold E;positivity) ?_
      (p.fixed_screen_mixed h b hx₀ hmatrix ha hw hv hr hs)
    filter_upwards [(ht.eventually (hw.and hmatrix)).filter_mono nhdsWithin_le_nhds] with t hu
    refine ⟨p.atMatrix_lp hu.1 hu.2 _,?_⟩
    have hi := (hb hu.1 0 x₀ hu.2 hx₀).1
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mul_pow |t| ‖v‖,sq_abs] at hi
    refine hi.trans_eq ?_
    unfold a
    ring
  filter_upwards [hmean,hvar,
    (ht.eventually (hw.and (hn.and hmatrix))).filter_mono nhdsWithin_le_nhds] with u hu hv hf
  have h₀ := p.matrix_law hf.1 hf.2.1 hf.2.2
  have h₁ := p.matrix_law h hl.le hx₀
  let f := Frozen.measured (supply P) (g.frozenSample (-(w+u • v).1) (w+u • v).2.1 (-N/100))
    (-N/100) x₀
  let a := Frozen.measured (supply P) (g.frozenSample (-w.1) w.2.1 (-N/100)) (-N/100) x₀
  have hd (k) (hk : lowProbe k) : |f k - a k| ≤ E*u := by
    unfold f a Frozen.measured
    rw [← (h₀ k).integral_eq,← (h₁ k).integral_eq]
    exact hu k hk
  constructor
  · intro i j
    exact (matrix_change (compare_modes hd) (G x₀) i j).trans_eq (by ring)
  · rw [frozenVar,frozenVar,Frozen.measuredVar,Frozen.measuredVar,
      ← (h₀ 0).variance_eq,← (h₁ 0).variance_eq]
    exact hv

end Shot
end Gauge
end Critical.Shield.Method.Vary
