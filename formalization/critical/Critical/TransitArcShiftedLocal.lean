import Critical.FastDropBalance
import Critical.AlarmMassLocal
import Critical.ContactClusterGroups

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcShiftLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 160000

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


theorem sliced_variance (m : Method q.setup)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (ι : Cutoff) {grid : Mesh q.setup N τ}
    (hn : n < grid.k) (hw : 0 < ρ) (hu : ρ ≤ 1) {H E D V : ℝ} (hv : 0 ≤ V) (hd : 0 ≤ D)
    (he : 0 ≤ E) (hk : 0 < κ) (hh : 0 < H)
    (hpad : 8*m.padding φ ι grid n ≤ H*ρ)
    (F : Fin cells.n → Tape n → ℝ)
    (hm : ∀ i, Measurable (F i)) (hb : ∀ i u, |F i u| ≤ D)
    (h₂ : ∀ i, (∫ z, (F i (m.restoredTape W φ ι grid n z))^2 ∂law₀) ≤ V)
    (hl : ∀ i R, H*ρ/8 ≤ R → ∀ u v : Tape n,
      (∀ l, ∀ x ∈ testing R (cells.center i), (u l x).re = (v l x).re) →
      |F i u - F i v| ≤ E * Real.exp (-κ*(R/ρ)))
    {Y : (ℕ → Ω) → ℝ} {a : ℝ} (hy : ∀ z, Y z+a =
      ρ^2 * ∑ i, F i (m.restoredTape W φ ι grid n z)) :
    variance Y law₀ ≤ regionalCost V (E * Real.exp (-(κ/16)*H)) D H (κ/16) := by
  let T (u : Tape n) := ρ^2 * ∑ i, F i u
  have ht : Measurable T := measurable_const.mul (Finset.measurable_sum _ fun i _ => hm i)
  let g := m.data W φ ι grid n
  let g' := m.restoredTape W φ ι grid n
  have h₀ : Nonempty (LocalCells W φ ι m grid n cells (T ∘ g) V E D H κ) := by
    refine ⟨⟨hn,hw,hu,hv,he,hd,hh,hk,hpad,F,fun z => rfl,hm,hb,?_,hl⟩⟩
    intro i
    have hz : Measurable (fun u => (F i u)^2) := (hm i).pow_const 2
    refine le_trans (le_of_eq ?_) (h₂ i)
    rw [← integral_map (m.data_measurable W φ ι grid n).aemeasurable hz.aestronglyMeasurable,
      ← integral_map (m.restoredTape_meas W φ ι grid n).aemeasurable hz.aestronglyMeasurable]
    exact congrArg (fun μ : Measure (Tape n) => ∫ y, (F i y)^2 ∂μ) (m.restore_law W φ ι grid n).symm
  obtain ⟨c,hc⟩ := h₀.some.regions.square
  have hh' : (∫ z, (T (g' z)-c)^2 ∂law₀) = ∫ z, (T (g z)-c)^2 ∂(supply P) := by
    have hz : Measurable (fun u => (T u-c)^2) := (ht.sub measurable_const).pow_const 2
    rw [← integral_map (m.restoredTape_meas W φ ι grid n).aemeasurable hz.aestronglyMeasurable,
      ← integral_map (m.data_measurable W φ ι grid n).aemeasurable hz.aestronglyMeasurable]
    exact congrArg (fun μ : Measure (Tape n) => ∫ y, (T y-c)^2 ∂μ) (m.restore_law W φ ι grid n)
  have heq : Y = fun z => T (g' z)-a := funext fun z => eq_sub_of_add_eq (hy z)
  have hT : MemLp (T ∘ g') 2 law₀ := by
    refine MemLp.of_bound (ht.comp (m.restoredTape_meas W φ ι grid n)).aestronglyMeasurable
      (ρ^2*(cells.n*D)) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,Function.comp_apply]
    unfold T
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (sq_nonneg _)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hb i (g' z))
  have hY : MemLp Y 2 law₀ := heq.symm ▸ hT.sub (memLp_const a)
  refine (Meter.variance_from_square hY (c-a)).trans ?_
  simp_rw [heq,sub_sub_sub_cancel_right]
  exact hh'.trans_le hc

end GridDrop
end Critical.Shield.Method.Vary
