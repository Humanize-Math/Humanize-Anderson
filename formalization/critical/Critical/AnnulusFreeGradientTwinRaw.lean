import Critical.AnnulusFreeGradientTwinSelected
import Critical.AnnulusFreeGradientTwinBasis
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusTwinRawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {hj : j < s.grid.k} {F ρ : ℝ}


variable {h} {z' : ℕ → Ω} {U E : ℝ}


variable {L Y : ℝ}


variable {k : ℕ} {c r γ : ℝ} {a b : UnitTorus}

theorem shared_read (h : s.Room w) (hj : j ≤ k)
    (hx : matchOn k (m.restoredTape W φ h.data.i s.grid k z)
      (m.restoredTape W φ h.data.i s.grid k z') a R) :
    matchOn j (m.restoredTape W φ h.data.i s.grid j z)
      (m.restoredTape W φ h.data.i s.grid j z') a R := by
  intro l y hy
  exact hx ⟨l.val,lt_of_lt_of_le l.isLt (Nat.add_le_add_right hj 2)⟩ y hy

theorem shared_input (h : s.Room w) (hj : j ≤ k)
    (hx : matchOn k (m.restoredTape W φ h.data.i s.grid k z)
      (m.restoredTape W φ h.data.i s.grid k z') a R) (hy : dist x a ≤ R) :
    auxiliary s j z x = auxiliary s j z' x := by
  unfold auxiliary
  rw [← m.jitter_data W φ h.data.i s.grid k hj,← m.jitter_data W φ h.data.i s.grid k hj]
  have he := hx (Method.channel k j) x hy
  exact congrArg (fun t => (⌊A⌋₊:ℝ)⁻¹*(Real.sqrt (s.grid.t (j+1)))^2*t) he

theorem close_probes (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ D C γ : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {k : ℕ}, k ≤ s.grid.k → ∀ {a b : UnitTorus} {R r c : ℝ},
      0 < r → Real.sqrt (s.grid.t k) ≤ r → D*r ≤ R → dist b a ≤ R/8 →
      c^8 ≤ Real.exp (γ*(R/r)) →
      ∀ {z z' : ℕ → Ω}, matchOn k (m.restoredTape W φ h.data.i s.grid k z)
        (m.restoredTape W φ h.data.i s.grid k z') a (3*R) →
      ∀ {j : ℕ} (hj : j < s.grid.k), j < k →
        ∀ x : UnitTorus, dist x b ≤ 2*R → h.ProbeClose hj z z' x C c := by
  obtain ⟨D,C,γ,hD,hC,hγ,hh⟩ := matched_selected W φ m B hp
  refine ⟨8*D,C,γ/2,by linarith only [hD],hC,by positivity,?_⟩
  filter_upwards [hh] with A hA s w h k hk a b R r c hr hs hR hb hc z z' hx j hj hj' x hxb
  have ht := s.grid.pos (j+1)
  let t := Real.sqrt (s.grid.t (j+1))
  have ht' : 0 < t := Real.sqrt_pos.mpr ht
  have hu : t ≤ r := (Real.sqrt_le_sqrt (s.grid.increasing hj' hk)).trans hs
  have hl := mul_le_mul_of_nonneg_right hD hr.le
  have htR : t ≤ R/8 := by linarith only [hu,hR,hl]
  have hxa : dist x a ≤ 2*R+R/8 := (dist_triangle x b a).trans (add_le_add hxb hb)
  refine ⟨h.shared_input hj'.le hx (by linarith only [hxa,htR,ht']),?_⟩
  intro y hy l f
  have he := (h.shared_read hj'.le hx).shrink (y:=y) (ρ:=R/2)
    (by linarith only [dist_triangle y x a,hxa,hy,htR,ht'])
  have ht₀ : D*t ≤ R/2 := by
    linarith only [mul_le_mul_of_nonneg_left hu (zero_le_one.trans hD),hR,htR,ht']
  have h₁ := hA h hj ht₀ he l
  have h₂ : c^8 ≤ Real.exp (γ*(R/2/t)) := by
    refine hc.trans (Real.exp_le_exp.mpr ?_)
    rw [show γ/2*(R/r) = γ*(R/2/r) by ring]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by linarith only [htR,ht']) ht' hu) hγ.le
  refine (mul_le_mul h₂ h₁ (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  change Real.exp (γ*(R/2/t)) * (_*(C*Real.exp (-(γ*(R/2/t))))) = _
  rw [Real.exp_neg]
  field_simp
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
