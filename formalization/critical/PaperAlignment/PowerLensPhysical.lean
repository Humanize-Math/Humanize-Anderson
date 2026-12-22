import PaperAlignment.EarlierFocusedBasePhysical
import PaperAlignment.PowerLensLongLocation
import PaperAlignment.PowerLensExtend
import PaperAlignment.PowerLensSpatial
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensPhysicalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces

open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)

local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot

variable {K₀ : ℝ}

variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))

variable {F c ξ U₀ : ℝ} {d}

variable {V : Input} {γ η Z E K' : ℝ} {e}

variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}


variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} {g₀ : TrueRule q}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}

open scoped ProbabilityTheory
variable {χ D₀ γ₀ ρ v Z₀ : ℝ} {a₁ a₂ : EarlierDrift}
variable {τ T S F₀ : ℝ} {a₀ : PulseInitial q} {g₁ g₂ : ℕ}

variable {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (uσ₁ : σ₁ ≤ 1/100)

theorem lens_all_price (i j : ℕ) (τ D : ℝ) :
    JumpPoly fun _ A => 2 * (A^i+A^j+1) * Real.exp (τ*D) := by
  repeat' first | exact JumpPoly.const _ | apply JumpPoly.powA | apply JumpPoly.mul | apply JumpPoly.add

include uσ₁ in
/-- All distances, including distances greater than A cubed, and the full
conditional approximation with respect to the original input noise. Both physical
probes use the same short heat. This statement concerns the initial row. -/
theorem T_supp_short_initial_all (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (b₀ : ℝ) (hb₀' : 0 ≤ b₀) (hβ : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup), historyExponent m = b₀ → ∀ {K u : ℝ}, SensorSetup W φ m B K u → RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ K₀ : ℝ, 2 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ (M : ℝ) (F : ℕ),
        ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧
        ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          Real.exp y ≤ (⌊A⌋₊:ℝ)^F * Tangent.Radii.radius N A θ 0 →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          ‖forward (Tangent.Radii.radius N A θ 0) x₀.2.1 X‖ ≤ H →
            ∀ (p : PT) (v : ℝ), 0 ≤ v →
            let Z := d.shortRowEntry hσ₁ (Nat.zero_le (Tangent.Radii.count N A θ)) X e.bound e.arc p
            let S := A^a * Real.exp (-(τ*v)) * H + Real.exp (-K₀*A)*H
            (v * Real.exp y ≤ dist p.1 p.2 → Bound ν₀ 128 Z S) ∧
            Bound ν₀ 128 (fun z => Z z - (ν₀)[Z | (rawInfo W (testing (v*Real.exp y) p.1)).space] z)
              S := by
  filter_upwards [T_supp_short_initial_local hσ₁ uσ₁ W φ b₀ hb₀' hβ,eventually_gt_atTop (0:ℝ)] with B hp hb
  intro q m hprice K u hs hcover hsc family hh hδ hgauge K₀ hK hK'
  obtain ⟨σ,hσ,hf⟩ :=
    T_supp_short_initial_separation hσ₁ uσ₁ family hh hb hδ hβ hcover hK'
  filter_upwards [hp m hprice hs hcover hsc family hh hδ hgauge K₀ hK hK',hf] with R hp hf
  filter_upwards [hp,hf] with J hp hf
  intro θ hθ M F
  obtain ⟨i,hsep⟩ := hf F
  obtain ⟨j,ρ,D,b,hρ,hD,hb,hlocal⟩ := hp hθ M F
  have hb' : 0 < b := zero_lt_one.trans_le hb
  let τ := min ρ (σ/b)
  have ht : 0 < τ := by unfold τ;positivity
  have hr : τ ≤ ρ := min_le_left _ _
  have hs₀ : τ*b ≤ σ := (le_div_iff₀ hb').mp (min_le_right _ _)
  have hs₁ : τ ≤ σ := (le_mul_of_one_le_right ht.le hb).trans hs₀
  obtain ⟨a,hcost⟩ := lens_all_price i j τ D
  refine ⟨a,τ,ht,?_⟩
  filter_upwards [hsep,hlocal,hcost,lens_power_eventually a,eventually_ge_atTop (6:ℝ),
    eventually_ge_atTop ((K₀+2)/τ)] with N hsep hlocal hcost hpower hN hK₁
  intro A C x₀ s d hreg hx hrun k hk y h₁ h₂ h₃ e X H hX p v hv Z S
  have hH := (norm_nonneg _).trans hX
  have hA := hN.trans d.fit.low
  have ha := s.pos
  have hD₁ : 0 < D := by linarith only [hD]
  have hbill := hcost A d.fit.low
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2*(A^i+A^j+1)*Real.exp (τ*D))] at hbill
  have hlow : A^i ≤ A^a := by
    refine le_trans ?_ ((le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ τ*D))).trans hbill)
    linarith only [show 0 ≤ A^i by positivity, show 0 ≤ A^j by positivity]
  have hfar := hsep d hx hrun hk y h₁ h₂ h₃ e X hX p
  have hnear := hlocal d hreg hx hrun hk y h₁ h₂ h₃ e X hX p
  constructor
  · intro hd
    exact (hfar v hd hv).mono (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul hlow (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hs₁ hv)))
        (Real.exp_pos _).le (by positivity)) hH)
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [ha])) hH))
  let I₀ := fun u : ℝ => (rawInfo W (testing (u*Real.exp y) p.1)).space
  have hI : ∀ u, I₀ u ≤ (inferInstance : MeasurableSpace (ℕ → Ω)) :=
    fun v => (rawInfo W (testing (v*Real.exp y) p.1)).le
  have hm : Monotone I₀ := fun _ _ h => rawInfo_mono (Metric.closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_right h (Real.exp_pos y).le))
  have hK₂ : K₀+2 ≤ τ*A^2 := by
    rw [mul_comm]
    exact (div_le_iff₀ ht).mp ((hK₁.trans d.fit.low).trans
      (le_self_pow₀ (by linarith only [hA] : 1 ≤ A) (by decide)))
  have he := hfar 0 (by rw [zero_mul];exact dist_nonneg) le_rfl
  refine Twin.lens_cond_outer (I:=I₀) hI hm hH hA hK₂ (hpower A d.fit.low)
    (he.integral (by decide)) ?_ v hv
  refine Twin.lens_cond_inner (d:=dist p.1 p.2/Real.exp y) hI hH hA hK hD hb
    (by positivity) ht hs₀ hr hbill ?_ ?_
  · intro t h₁' h₂'
    exact hfar t ((le_div_iff₀ (Real.exp_pos y)).mp h₂') h₁'
  intro t h₁' h₂' hd
  refine hnear t h₁' h₂' ?_
  simpa only [div_mul_eq_mul_div] using (div_le_iff₀ (Real.exp_pos y)).mp hd

end Board
end Gauge
end Critical.Shield.Method.Vary
end
