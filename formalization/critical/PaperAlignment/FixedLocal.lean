import PaperAlignment.FixedRegular
import PaperAlignment.FixedLimit

/-! Uniform Lipschitz estimates for the finite set of probes defining a
fixed matrix and variance on a neighborhood of each admissible point. -/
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


variable {g : Gauge W φ m B A} {w u : Input} {b : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot (-N/100)) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "e" => torusOperatorMode 1
local notation "t₀" => radiusTime y

theorem matrix_regular (p₁ : g.Shot (-N/100)) (b : State) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w u : Input}, g.Room w → g.Room u → Allows β w b → Allows β u b →
      A ≤ -w.1 → A ≤ -u.1 →
      |g.frozenVar N w b - g.frozenVar N u b| ≤ C * dist w u ∧
      ∀ i j, |g.frozenMatrix N w b i j - g.frozenMatrix N u b i j| ≤ C * dist w u := by
  choose L hL h using p₁.atMatrix_regular b
  have hh : ∀ᶠ X in atTop, ∀ k, lowProbe k → L k ≤ X := by
    have hh : ∀ᶠ X in atTop, ∀ i j, L (Difference.direction i j) ≤ X ∧
        L (-Difference.direction i j) ≤ X :=
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
        (eventually_ge_atTop _).and (eventually_ge_atTop _)
    filter_upwards [hh,eventually_ge_atTop (L 0)] with X hx h₀
    rintro k (rfl | ⟨i,j,hk|hk⟩)
    · exact h₀
    · rw [hk];exact (hx i j).1
    · rw [hk];exact (hx i j).2
  obtain ⟨C,hC⟩ := hh.exists
  have hc := (hL 0).trans (hC 0 (Or.inl rfl))
  refine ⟨4*C,by positivity,?_⟩
  intro w u hw hu hb hb' ha ha'
  have h₀ := p₁.matrix_law hw ha hb
  have h₁ := p₁.matrix_law hu ha' hb'
  constructor
  · rw [frozenVar,frozenVar,Frozen.measuredVar,Frozen.measuredVar,
      ← (h₀ 0).variance_eq,← (h₁ 0).variance_eq]
    exact (h 0 hw hu hb hb').2.trans (mul_le_mul_of_nonneg_right
      ((hC 0 (Or.inl rfl)).trans (by linarith only [hc])) dist_nonneg)
  intro i j
  let f := Frozen.measured (supply P) (g.frozenSample (-w.1) w.2.1 (-N/100)) (-N/100) b
  let a := Frozen.measured (supply P) (g.frozenSample (-u.1) u.2.1 (-N/100)) (-N/100) b
  have hd (k) (hk : lowProbe k) : |f k - a k| ≤ C*dist w u := by
    unfold f a Frozen.measured
    rw [← (h₀ k).integral_eq,← (h₁ k).integral_eq]
    exact (h k hw hu hb hb').1.trans (mul_le_mul_of_nonneg_right (hC k hk) dist_nonneg)
  have hh (l r : Fin 4) : |TwoLoop.Physical.diff f l r - TwoLoop.Physical.diff a l r| ≤
      2*(C*dist w u) := by
    simp only [TwoLoop.Physical.diff,← sub_div,abs_div]
    refine le_trans (div_le_self (abs_nonneg _) (Difference.unit_range.1.trans
      (le_abs_self _))) ?_
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (hd 0 (Or.inl rfl)),
      abs_le.mp (hd _ (Or.inr ⟨l,r,Or.inl rfl⟩)),abs_le.mp (hd _ (Or.inr ⟨l,r,Or.inr rfl⟩))]
  exact (matrix_change hh (G b) i j).trans_eq (by ring)

end Shot

def FixedModes (g : Gauge W φ m B A) (N : ℝ) (w : Input) (b : State) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ U ∈ 𝓝 w, ∀ u ∈ U, ∀ v ∈ U,
    |g.frozenVar N u b - g.frozenVar N v b| ≤ K*dist u v ∧
    ∀ i j, |g.frozenMatrix N u b i j - g.frozenMatrix N v b i j| ≤ K*dist u v

theorem fixed_modes (hw : ∀ᶠ u in 𝓝 w, g.Room u) (ha : A < -w.1)
    (hb : ∀ᶠ u in 𝓝 w, Shot.Allows β u b) (p : g.Shot (-N/100)) :
    g.FixedModes N w b := by
  obtain ⟨C,hC,hs⟩ := p.matrix_regular b
  have hn : ∀ᶠ u in 𝓝 w, A ≤ -u.1 :=
    continuous_fst.neg.continuousAt.eventually (le_mem_nhds ha)
  refine ⟨1+C,by positivity,_,hw.and (hb.and hn),?_⟩
  rintro u ⟨hu,hu',hu₁⟩ v ⟨hv,hv',hv₁⟩
  have hh := hs hu hv hu' hv' hu₁ hv₁
  have hC' : C*dist u v ≤ (1+C)*dist u v :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) dist_nonneg
  exact ⟨hh.1.trans hC',fun i j => (hh.2 i j).trans hC'⟩

end Gauge
end Critical.Shield.Method.Vary
