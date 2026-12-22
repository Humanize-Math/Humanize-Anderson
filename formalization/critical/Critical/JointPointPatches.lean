import Critical.JointPointKernel

/-! The finite-range patch decomposition and the bounded covariance
weight apply to a pre-insertion time in any already trusted prefix. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

open Alarm.Mass.Force

def CutBounds (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ)
    (x C H : ℝ) {t : ℝ} (ht : 0 < t) :=
  let w := Real.exp x
  let V := courseField a j x
  let N := a.i.length
  (∀ k : Kernel (supply P) V ht, k.weight w ≤ H) ∧
  ∀ ψ, ∃ d : ℝ, 0 ≤ d ∧ d ≤ C*N*w ∧
    Nonempty (Patches (supply P) V ht ψ w d (C*w^2*N^4) (C*w^2*N^(-60:ℝ)))

theorem cut_bounds (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) :
    ∃ C H : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ ∀ᶠ N in atTop,
    ∀ {a : Course (Space Ω) m}, a.i.length = N → AdmissibleRecord W φ q m L B J a →
    ∀ {j}, j < a.r.k → priorSafe a P j → ∀ {x}, x ∈ a.r.arc j →
      CutBounds a P j x C H (peeling x) := by
  let α : ℝ := 1/16
  have hα : 0 < α := by norm_num [α]
  obtain ⟨A,b,hA,hb,hb'⟩ := physical_mixing W φ m (L+1) B hα
    (diagonal_tail (half_pos hα) _)
  obtain ⟨H,hH,hh⟩ := integrated_mixing hb hA
  obtain ⟨C,hC,hc⟩ := physical_patches W φ m (L+1) B hα
  refine ⟨C,H,hC,hH,?_⟩
  filter_upwards [hb',hc] with N hbc hcp
  intro a ha he j hj hs x hx
  have hpre : a.Blended P hα A b ∧ a.Covered P hα C := by
    have hu := he.origin
    clear he hs hx hj
    obtain ⟨R,i,c,ξ,G,hG,hn,r,fit,start,hp,hm,_,rfl⟩ := hu
    exact ⟨hbc (x := ξ) hG hn r fit start hp hm ha.symm hα ⟨by linarith, by linarith⟩,
      hcp (x := ξ) hG hn r fit start hp hm ha.symm⟩
  obtain ⟨hl,hu⟩ := arc_interval (a := a) hj hx
  obtain ⟨b,hb⟩ := he.frozen hj hx
  have hp := hs.exponential he hj.le
  have hw := Real.exp_pos x
  have ht := mul_pos hα (sq_pos_of_pos hw)
  have hc' : CutBounds a P j x C H ht := by
    unfold CutBounds
    rw [hb]
    refine ⟨fun k => hh k hw (hpre.1 j hj hw hl hu hp b k),?_⟩
    exact hpre.2 j hj hw hl hu b
  have hu {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s = t) :
      CutBounds a P j x C H hs → CutBounds a P j x C H ht := by subst t; exact id
  exact hu ht (peeling x) (by unfold radiusTime α; ring) hc'

end Critical.Shield.Method
