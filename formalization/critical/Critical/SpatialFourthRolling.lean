import Critical.SpatialFourthTie
import Critical.AnnulusFrozenControl

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthRollingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000
set_option synthInstance.maxHeartbeats 96000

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


open Shot Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {κ H Q y R : ℝ} {k : ℕ}



set_option Elab.async false
variable [StandardBorelSpace Ω] [Nonempty Ω]

def Arranged (s : Gauge W φ m B A) (h : s.Room w) (k n : ℕ) (D C : ℝ)
    (z : ℕ → Ω) :=
  ∃ F, GoodLayout (s.mesh w.2.1) F k n D C ∧ ∀ l < k, F l = h.frozenMask l z

theorem arranged (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (prof : m.Profiles)
    (hb : 0 < B) (hκ : 0 < κ) (hQ : 0 ≤ Q) (hh : Q+10 ≤ H) :
    ∃ (n : ℕ) (C γ₀ : ℝ), 0 ≤ C ∧ 0 < γ₀ ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {k : ℕ} (h : s.Room w),
      -w.1 = A → Trajectory.Body.Safe β J A w.2.1 → k ≤ (s.lockedSample w.2.1).r.k →
      LockedTests W φ (s.lockedSample w.2.1) k κ H →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 2*Real.exp (-Q*A) ∧
        ∀ z ∉ E, Arranged s h k n (Real.exp (γ*A)) C z := by
  obtain ⟨n,C,γ₀,hC,hγ₀,h₁⟩ := m.spatial_windows W φ prof (by norm_num : (0:ℝ) ≤ 2+1)
    hb hQ (half_pos hκ)
  refine ⟨n,C,γ₀,hC,hγ₀,?_⟩
  intro γ hγ hγ'
  filter_upwards [h₁ hγ hγ'] with A h₂ s w k g hw hx hk ht
  let p := record s.pos w.2.1
  let hG := matrixCube_of_upper p.symm p.cube
  let Z := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  let r := s.mesh w.2.1
  let hr := (s.start w.2.1).good.2.1.1
  have he' := h₂ (c := p.c) (x := Z) hG hr r (s.start w.2.1)
    (point_mass p.size.length p.mass) (principal s.pos w.2.1 hx s.large)
    (s.locked_regular_sample hx) (k:=k) hk ht.trusted (ht.price hκ le_rfl hk hh)
  obtain ⟨E,hE,he,hb⟩ := m.sampled_layout W φ p.i r p.c p.kinetic
    (Readout.reference p) hr k he'
  refine ⟨E,hE,he,?_⟩
  intro z hz
  obtain ⟨F,hF,hF'⟩ := hb z hz
  refine ⟨F,hF,fun l hl => (hF' l hl).trans ?_⟩
  exact frozen_coupled_mask s hr
    (congrArg (fun u : ℝ => (⌊u⌋₊:ℝ)) (record_length s.pos w.2.1))
    g hw r (s.mesh_eq w.2.1).2 (s.mesh_eq w.2.1).1 z l (hl.trans_le (hk.trans_eq (s.mesh_eq w.2.1).1))

end Gauge
end Critical.Shield.Method.Vary
