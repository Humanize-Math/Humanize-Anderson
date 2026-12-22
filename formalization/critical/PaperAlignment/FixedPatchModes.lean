import PaperAlignment.FixedPatchChange

/-! Movement of both physical endpoints at a single frozen reference for each increment. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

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

local notation "Pair" => Input × State
local notation "j₀" => g.grid.firstFace (-N/100)
open Tangent
variable {x₁ : State}

variable (hmatrix : ∀ᶠ a : Pair in 𝓝 (w,x₀), Allows β a.1 a.2)
local notation "E₀" => h.safe j₀


variable {ε : ℝ}

private theorem patch_compare {f a : Grid 4 → ℝ} {Y : ℝ}
    (hd : ∀ k, lowProbe k → |f k - a k| ≤ Y) (l r : Fin 4) :
    |TwoLoop.Physical.diff f l r - TwoLoop.Physical.diff a l r| ≤ 2*Y := by
  simp only [TwoLoop.Physical.diff,← sub_div,abs_div]
  refine le_trans (div_le_self (abs_nonneg _) (Difference.unit_range.1.trans
    (le_abs_self _))) ?_
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (hd 0 (Or.inl rfl)),
    abs_le.mp (hd _ (Or.inr ⟨l,r,Or.inl rfl⟩)),abs_le.mp (hd _ (Or.inr ⟨l,r,Or.inr rfl⟩))]

include b hmatrix in
theorem patch_measurements (ha : N ≤ A) (hl : A < -w.1) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (he : 0 ≤ ε)
    (hr : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hs : p.AtReference h hx₀ v ε) :
    let E := ε+4*Real.exp (-A)
    ∀ᶠ a : Pair × ℝ in offsets (w,x₀),
      (∀ i j, |g.frozenMatrix N (a.1.1 + a.2 • v) a.1.2 i j - g.frozenMatrix N a.1.1 a.1.2 i j| ≤
        4*E*|a.2|) ∧ |g.frozenVar N (a.1.1 + a.2 • v) a.1.2 - g.frozenVar N a.1.1 a.1.2| ≤
        3*E*|a.2| := by
  intro E
  have hn : ∀ᶠ u in 𝓝 w, A ≤ -u.1 :=
    continuous_fst.neg.continuousAt.eventually (le_mem_nhds hl)
  let H := fun (t : Pair × ℝ) k => |(∫ z, p.atMatrix t.1.2 k (t.1.1+t.2 • v) z ∂ν₀) -
      (∫ z, p.atMatrix t.1.2 k t.1.1 z ∂ν₀)| ≤ E*|t.2|
  have hh (k) (hk : lowProbe k) : ∀ᶠ t in offsets (w,x₀), H t k :=
    p.patch_mean h b hx₀ hmatrix ha hw hv hk hr hs
  have hmean : ∀ᶠ t in offsets (w,x₀), ∀ k, lowProbe k → H t k := by
    have h₁ : ∀ᶠ u in offsets (w,x₀), ∀ i j, H u (Difference.direction i j) ∧
        H u (-Difference.direction i j) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
        (hh _ (Or.inr ⟨i,j,Or.inl rfl⟩)).and (hh _ (Or.inr ⟨i,j,Or.inr rfl⟩))
    filter_upwards [hh 0 (Or.inl rfl),h₁] with u hu hf
    rintro k (rfl | ⟨i,j,hk|hk⟩)
    · exact hu
    · rw [hk];exact (hf i j).1
    · rw [hk];exact (hf i j).2
  

  have hc := ((continuous_fst.tendsto (w,x₀)).eventually (hw.and hn)).and hmatrix
  filter_upwards [hmean,p.patch_var h b hx₀ hmatrix ha hw hv he hr hs,
    offsets_base.eventually hc,(pair_move v).eventually hc] with t hu hv hl' hf
  have h₀ := p.matrix_law hf.1.1 hf.1.2 hf.2
  have h₁ := p.matrix_law hl'.1.1 hl'.1.2 hl'.2
  let f := Frozen.measured (supply P) (g.frozenSample (-(t.1.1+t.2 • v).1) (t.1.1+t.2 • v).2.1 (-N/100))
    (-N/100) t.1.2
  let a := Frozen.measured (supply P) (g.frozenSample (-t.1.1.1) t.1.1.2.1 (-N/100)) (-N/100) t.1.2
  have hd (k) (hk : lowProbe k) : |f k - a k| ≤ E*|t.2| := by
    unfold f a Frozen.measured
    rw [← (h₀ k).integral_eq,← (h₁ k).integral_eq]
    exact hu k hk
  constructor
  · intro i j
    exact (matrix_change (patch_compare hd) (G t.1.2) i j).trans_eq (by ring)
  · rw [frozenVar,frozenVar,Frozen.measuredVar,Frozen.measuredVar,
      ← (h₀ 0).variance_eq,← (h₁ 0).variance_eq]
    exact hv


end Shot
end Gauge
end Critical.Shield.Method.Vary
