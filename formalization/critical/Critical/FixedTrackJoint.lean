import Critical.FixedTrackTime

/-! A single smooth Fourier-valued function contains every fixed-screen readout.
The scale changes only frozen coordinates of its argument. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal Topology InnerProductSpace
local instance fixedTrackJointInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 125000



namespace FixedTrack
open Screen
open Alarm.Mass



abbrev Extras := Operator × Operator × Operator × Operator
abbrev InputSpace := Triple × Extras

def extras (s σ : ℝ) : Extras := (iso.L s,iso.F s,iso.shortGreen s,(Complex.I*(σ:ℂ)) • free.G)

theorem extras_cont {s σ : ℕ → ℝ} {a b : ℝ}
    (hs : Tendsto s atTop (𝓝 a)) (hσ : Tendsto σ atTop (𝓝 b)) :
    Tendsto (fun n => extras (s n) (σ n)) atTop (𝓝 (extras a b)) :=
  (((L_cont iso).tendsto _).comp hs).prodMk_nhds
    ((((F_cont iso).tendsto _).comp hs).prodMk_nhds
      ((((short_cont iso).tendsto _).comp hs).prodMk_nhds
        ((tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hσ)).smul tendsto_const_nhds)))

def first (p : InputSpace) := p.1.1 + (p.1.2.2+p.2.1)*free.G
def greenValue (p : InputSpace) := free.G * Ring.inverse (first p)
def effective (p : InputSpace) := -(p.2.2.1 * (greenValue p - p.2.2.2.1) * p.2.2.1)
def second (p : InputSpace) := principal free + effective p*free.G - p.2.2.2.2
def read (p : InputSpace) := image (free.G * Ring.inverse (second p))

private theorem inv {T : Operator} (h : IsUnit T) : ContDiffAt ℝ 1 Ring.inverse T := by
  obtain ⟨u,rfl⟩ := h
  exact contDiffAt_ringInverse ℝ u

private theorem first_smooth (p : InputSpace) : ContDiffAt ℝ 1 first p := by
  have hw : ContDiffAt ℝ 1 (fun t : InputSpace => t.1) p := contDiffAt_fst
  have hv : ContDiffAt ℝ 1 (fun t : InputSpace => t.2) p := contDiffAt_snd
  exact hw.fst.add ((hw.snd.snd.add hv.fst).mul (contDiffAt_const (c:=free.G)))

private theorem effective_smooth (p : InputSpace) (h₁ : IsUnit (first p)) :
    ContDiffAt ℝ 1 effective p := by
  have hv : ContDiffAt ℝ 1 (fun t : InputSpace => t.2) p := contDiffAt_snd
  have he : ContDiffAt ℝ 1 greenValue p :=
    (contDiffAt_const (c:=free.G)).mul ((inv h₁).comp p (first_smooth p))
  exact ((hv.snd.fst.mul (he.sub hv.snd.snd.fst)).mul hv.snd.fst).neg

private theorem second_smooth (p : InputSpace) (h₁ : IsUnit (first p)) : ContDiffAt ℝ 1 second p := by
  have hv : ContDiffAt ℝ 1 (fun t : InputSpace => t.2) p := contDiffAt_snd
  exact ((contDiffAt_const (c:=principal free)).add
    ((effective_smooth p h₁).mul (contDiffAt_const (c:=free.G)))).sub hv.snd.snd.snd

private theorem inverse_smooth (p : InputSpace)
    (h₁ : IsUnit (first p)) (h₂ : IsUnit (second p)) : ContDiffAt ℝ 1 read p := by
  have hr : ContDiffAt ℝ 1 (fun t => free.G * Ring.inverse (second t)) p :=
    (contDiffAt_const (c:=free.G)).mul ((inv h₂).comp p (second_smooth p h₁))
  have hi : ContDiff ℝ 1 image := image.contDiff
  exact hi.contDiffAt.comp p hr

theorem smooth {Y : Type} [MeasurableSpace Y] {β σ : ℝ} (d : Contact Y β) (z : Y)
    (ha : Screen.Near d.a β) (hd : β ≤ 1) (hσ : 0 < σ) :
    ContDiffAt ℝ 1 read (triple d z,extras d.s σ) := by
  exact inverse_smooth _ (terminal_spec d z ha hd).1 (terminal_damp d z ha hd hσ).1

theorem frozen {θ : ℕ → ℝ} {X : ℕ → Extras} {x : Extras}
    (hn : ∀ᶠ n in atTop, θ n ≠ 0) (hh : Tendsto X atTop (𝓝 x)) :
    Chord θ X X x 0 :=
  ⟨hn,hh,hh,by simpa only [sub_self,smul_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:Extras)) atTop (𝓝 0))⟩

end FixedTrack
end Critical.Shield.Method.Vary.Lens
