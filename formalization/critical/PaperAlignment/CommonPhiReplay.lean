import PaperAlignment.CommonPhiRestore

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiReplayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open scoped ContinuousMap
variable {hₐ : matrixCube Gₐ (1/8)} {j k : ℕ}

namespace Allowed
variable (h : Allowed a L x) (hₐ : matrixCube Gₐ (1/8))
theorem phiReplay (u v : Space Ω)
    (huv : m.data W φ h.data.i a.grid j u = m.data W φ h.data.i a.grid j v)
    (hk : k ≤ j) :
    ((h.phiStrip hₐ).pre k).V u = ((h.phiStrip hₐ).pre k).V v := by
  induction k with
  | zero =>
    have he : Resampling.field φ (Seed.copy W 0) h.data.i u =
      Resampling.field φ (Seed.copy W 0) h.data.i v := congrFun huv 0
    change h.base.V u = h.base.V v
    simp only [base,Seed.sample,he]
  | succ k ih =>
    let p := (h.phiStrip hₐ).pre k
    have hi : p.V u = p.V v := ih (Nat.le_of_succ_le hk)
    have ha : p.A u = p.A v := by rw [Sample.A,Sample.A,hi]
    have hf : (h.phiNode hₐ k).F u = (h.phiNode hₐ k).F v := by
      funext y
      unfold p at ha
      simp only [phiNode,rawTest,Probes.choice,Probes.run,ha]
    have he : m.input W a.grid ⌊n⌋₊ k u = m.input W a.grid ⌊n⌋₊ k v := by
      rw [← m.jitter_data W φ h.data.i a.grid j (Nat.le_of_succ_le hk) u, huv,
        m.jitter_data W φ h.data.i a.grid j (Nat.le_of_succ_le hk) v]
    have hh : h.phiMask hₐ k u = h.phiMask hₐ k v := by
      ext z
      simp only [phiMask,Choice.mask,ContinuousMap.coe_mk,Choice.smooth,hf,he]
    unfold p at hi
    rw [h.phiEvolve hₐ u k,h.phiEvolve hₐ v k,hi,hh]

variable [StandardBorelSpace Ω]
theorem phiRestoredAverage (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)
    (hσ : 0 < σ) (f : UnitTorusL2) :
    ((h.phiView hₐ hj hs).onSource W).average (Seed.product P) σ f =
    (h.phiView hₐ hj hs).average (normalProduct (Seed.product P)) σ f :=
  restored_average (a:=a) (i:=h.data.i) (j:=j) (φ:=φ) (h.phiView hₐ hj hs)
    (fun u v he => h.phiReplay hₐ u v he le_rfl) hσ f
end Allowed

variable [StandardBorelSpace Ω]
theorem Interior.phiRestoredPath (h : Interior a L x) (hₐ : matrixCube Gₐ (1/8))
    (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j) (v : State) (u : ℝ)
    (hσ : 0 < σ) (f : UnitTorusL2) :
    ((h.phiPath hₐ hj hs v u).onSource W).average (Seed.product P) σ f =
    (h.phiPath hₐ hj hs v u).average (normalProduct (Seed.product P)) σ f := by
  unfold phiPath
  split <;> exact Allowed.phiRestoredAverage _ _ _ _ hσ f

theorem PhiPlane.phiRestoredRisk {w : Input} (h : PhiPlane a hₐ w) (hj : j ≤ a.grid.k) :
    (P₀).real (restore W ⁻¹' h.safe j)ᶜ = (Q₀).real (h.safe j)ᶜ := by
  unfold Measure.real
  apply congrArg ENNReal.toReal
  apply restored_event (a:=a) (i:=h.allowed.data.i) (φ:=φ) (j:=j) (h.safe_meas hj).compl
  intro u v huv
  rw [PhiPlane.safe,compl_compl]
  rintro (hc | hf)
  · left
    have he : Resampling.field φ (Seed.copy W 0) h.toPosition.data.i u =
      Resampling.field φ (Seed.copy W 0) h.toPosition.data.i v := congrFun huv 0
    simpa only [clip,changed,Set.mem_setOf,he] using hc
  · right
    obtain ⟨k,hk,hf⟩ := Set.mem_iUnion₂.mp hf
    apply Set.mem_iUnion₂.mpr
    refine ⟨k,hk,?_⟩
    have he : (h.stage k).V u = (h.stage k).V v := h.allowed.phiReplay hₐ u v huv
      (Finset.mem_range.mp hk).le
    have hu : (h.stage k).A u = (h.stage k).A v := by rw [Sample.A,Sample.A,he]
    simpa only [PhiPlane.fault,Gauge.Strike.zone,Set.mem_setOf,Probes.run,hu] using hf

#print axioms Interior.phiRestoredPath
#print axioms PhiPlane.phiRestoredRisk
end Critical.Shield.Prescribed
