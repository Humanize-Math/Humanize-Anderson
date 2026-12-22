import Critical.FastDropRare
import Critical.AlarmMassLocal
import Critical.ContactClusterGroups

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastDropRegionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace GridDrop
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}

  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

open Meter.Drop

variable {ρ : ℝ} {cells : Cover ρ} {ι : Cutoff} {n : ℕ} {τ : ℝ}
  {grid : Mesh q.setup N τ}

structure Budget (ρ : ℝ) where
  D : ℝ
  J : ℝ
  α : ℝ
  U : ℝ
  E : ℝ
  K : ℝ
  H : ℝ
  κ : ℝ
  lower : 0 < ρ
  upper : ρ ≤ 1
  radius : 0 < D
  rare : 0 ≤ J
  level : 0 < α
  moment : 0 ≤ U
  small : 0 ≤ E
  size : 0 ≤ K
  sep : 0 < H
  decay : 0 < κ

def Budget.second (d : Budget ρ) := d.U / d.α + d.α*((2*d.D+1)^4*d.J)

def Budget.cost (d : Budget ρ) :=
  regionalCost d.second (d.E * Real.exp (-(d.κ/16)*d.H)) d.K d.H (d.κ/16)

structure Sites (d : Budget ρ) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (ι : Cutoff) (grid : Mesh q.setup N τ)
    (n : ℕ) (cells : Cover ρ) (X : Fin cells.n → (ℕ → Ω) → ℝ) where
  layer : n < grid.k
  pad : 8*m.padding φ ι grid n ≤ d.H*ρ
  F : Fin cells.n → Tape n → ℝ
  code : ∀ i z, X i z = F i (m.restoredTape W φ ι grid n z)
  meas : ∀ i, Measurable (F i)
  bound : ∀ i u, |F i u| ≤ d.K
  moment : ∀ i, (∫ z, (X i z)^4 ∂law₀) ≤ d.U
  localize : ∀ i R, d.H*ρ/8 ≤ R → ∀ u v : Tape n,
    (∀ l, ∀ x ∈ testing R (cells.center i), (u l x).re = (v l x).re) →
    |F i u - F i v| ≤ d.E * Real.exp (-d.κ*(R/ρ))

variable {d : Budget ρ} {X : Fin cells.n → (ℕ → Ω) → ℝ}

theorem Sites.scatter (h : Sites d W φ m ι grid n cells X)
    {Live : Fin cells.n → Set (ℕ → Ω)}
    (hm : ∀ l, MeasurableSet (Live l)) (ha : ∀ l, (law₀).real (Live l) ≤ d.J)
    (hn : ∀ i z, (∀ l ∈ Alarm.Mass.neighborhood cells i d.D, z ∉ Live l) → X i z = 0)
    {Y : (ℕ → Ω) → ℝ} (hy : ∀ z, Y z = ρ^2 * ∑ i, X i z) (hc : d.cost ≤ A^2) :
    Scatter law₀ Y (ρ^2*(cells.n*d.K)) A := by
  let T (u : Tape n) := ρ^2 * ∑ i, h.F i u
  have ht : Measurable T := measurable_const.mul (Finset.measurable_sum _ fun i _ => h.meas i)
  have he (z : ℕ → Ω) : Y z = T (m.restoredTape W φ ι grid n z) := by
    rw [hy]
    simp only [T,h.code]
  let g := m.data W φ ι grid n
  let g' := m.restoredTape W φ ι grid n
  have hh {Z : Tape n → ℝ} (hz : Measurable Z) :
      (∫ z, Z (g' z) ∂law₀) = ∫ z, Z (g z) ∂(supply P) := by
    rw [← integral_map (m.restoredTape_meas W φ ι grid n).aemeasurable hz.aestronglyMeasurable,
      ← integral_map (m.data_measurable W φ ι grid n).aemeasurable hz.aestronglyMeasurable]
    exact congrArg (fun μ : Measure (Tape n) => ∫ y, Z y ∂μ) (m.restore_law W φ ι grid n)
  have hu : 0 ≤ d.second := by
    have := d.moment
    have := d.level
    have := d.rare
    unfold Budget.second
    positivity
  have h₀ : Nonempty (LocalCells W φ ι m grid n cells (T ∘ g) d.second d.E d.K d.H d.κ) := by
    refine ⟨⟨h.layer,d.lower,d.upper,hu,d.small,d.size,d.sep,d.decay,h.pad,h.F,
      fun _ => rfl,h.meas,h.bound,?_,h.localize⟩⟩
    intro i
    have h₁ : Measurable (X i) := by
      rw [funext (h.code i)]
      exact (h.meas i).comp (m.restoredTape_meas W φ ι grid n)
    have h₂ : ∀ z, |X i z| ≤ d.K := fun z => by rw [h.code]; exact h.bound i _
    have hj := Meter.Drop.rare cells i d.lower d.upper d.radius d.rare d.level hm ha h₁ h₂
      (h.moment i) (hn i)
    simp_rw [h.code] at hj
    exact (hh (Z := fun u => (h.F i u)^2) ((h.meas i).pow_const 2)).symm.trans_le hj
  refine ⟨?_,?_,?_⟩
  · rw [funext he]
    exact ht.comp (m.restoredTape_meas W φ ι grid n)
  · intro z
    rw [hy,abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (sq_nonneg _)
    have h₁ : ∀ i ∈ Finset.univ, |X i z| ≤ d.K := fun i _ => by rw [h.code]; exact h.bound i _
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum h₁
  obtain ⟨c,hc'⟩ := h₀.some.regions.square
  refine ⟨c,?_⟩
  simp_rw [he]
  exact (hh (Z := fun u => (T u-c)^2) ((ht.sub measurable_const).pow_const 2)).trans_le
    (hc'.trans hc)

end GridDrop
end Critical.Shield.Method.Vary

