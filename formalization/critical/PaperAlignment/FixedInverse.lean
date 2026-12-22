import PaperAlignment.FixedMatrix

/-! On one and the same tape a single square-integrable majorant
works simultaneously for every allowed measurement. -/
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
variable (p : g.Shot y) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y

theorem matrix_inverse (hb : Allows β w b) (z : ℕ → Ω) :
    IsDomainInverse ((matrixHeat (G b) (cube b hb.1)).screened (-y) ((c₀).b.A z))
      (reaction (c₀).b t₀ (kinetic b) z) := by
  have he := ((p.secure_read h hb).solve z).1
  have hs : screen t₀ (kinetic b) = (matrixHeat (G b) (cube b hb.1)).L (-y) := by
    ext f : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [screen,harmonics_repr (shift_sum (Mass.pos y) hb.1),
      RealAxis.HeatSymbol.L,torusFourierMultiplier_repr,
      show RealAxis.HeatSymbol.time (-y) = t₀ by
        change Real.exp (- -y)^2 = _
        rw [neg_neg]
        rfl]
    rfl
  rw [hs] at he
  exact he

theorem matrix_majorant :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w u : Input} (hw : g.Room w) (hu : g.Room u),
      ∃ D : (ℕ → Ω) → ℝ, Integrable (fun z => D z ^ 2) ν₀ ∧
        (∫ z, D z ^ 2 ∂ν₀) ≤ C*dist w u ^ 2 ∧
        ∀ b : State, Allows β w b → Allows β u b → ∀ z,
          ‖reaction (hw.contact p.bound p.arc).b t₀ (kinetic b) z -
            reaction (hu.contact p.bound p.arc).b t₀ (kinetic b) z‖ ≤ D z := by
  obtain ⟨K,hK,hs⟩ := g.start_square
  let M := q.setup.potential/g.startTime
  have hm : 0 ≤ M := div_nonneg q.setup.bound g.startTime_pos.le
  let T := 2*(t₀/β)
  have ht : 0 ≤ T := mul_nonneg (by norm_num) (div_nonneg (Mass.pos y).le q.beta.le)
  let L := T*(8*(1+M*T)+T)
  have hl : 0 ≤ L := by unfold L; positivity
  let j := g.grid.firstFace y
  obtain ⟨C,hC,hc⟩ := m.phase_change W g.grid g.rolling_good.2.1.1 j hm
  let H := L*C
  refine ⟨H^2*K,by positivity,?_⟩
  intro w u h f
  obtain ⟨D,hi,hd,hv⟩ := hs h f
  refine ⟨fun z => H*D z,?_,?_,?_⟩
  · simp only [mul_pow]
    exact hi.const_mul (H^2)
  · simp only [mul_pow]
    rw [integral_const_mul,mul_assoc (H^2) K]
    exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)
  intro b hbw hbu z
  let d := h.contact p.bound p.arc
  let e := f.contact p.bound p.arc
  have h₀ := dist_nonneg.trans (hv z).1
  have h₁ (i k) := (h.matrix_dist f i k).trans (hv z).1
  have hp := mul_nonneg (zero_le_one.trans hC) h₀
  have hv₂ : ‖e.b.V z‖ ≤ M := f.bounded p.bound _
  have h₂ : ‖d.b.V z - e.b.V z‖ ≤ C*D z :=
    hc (restore W z) h.cube f.cube h.source f.source rfl rfl
      (h.stages p.bound _) (f.stages p.bound _) h₀ h₁ (hv z).2
  change _ ≤ L*C*D z
  rw [mul_assoc L C]
  exact VaryMatrix.inverse_compare (s:=-y) (a:=matrixHeat (G b) (cube b hbw.1)) (b:=matrixHeat (G b) (cube b hbu.1)) (d:=d.b) (e:=e.b) (z:=z)
    h.cube f.cube (h.kinetic_stage j) (f.kinetic_stage j)
    hp (fun i k => (h₁ i k).trans (le_mul_of_one_le_left h₀ hC))
    h₂ hv₂ (Or.inl rfl) (p.matrix_inverse h hbw z) (p.matrix_inverse f hbu z)
    (((p.secure_read h hbw).solve z).2) (((p.secure_read f hbu).solve z).2)

end Shot
end Gauge
end Critical.Shield.Method.Vary
