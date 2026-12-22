import PaperAlignment.VaryEndpointRouteFaces

/-! The derivative along the bare mass segment with the true initial matrix. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance varyEndpointRouteBandFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {N K B J : ℝ}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Critical.Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


variable {α T : ℝ} {ι : Type*} {l : Filter ι} {x : ι → VaryEndpoint.Frame} {u : ℝ}
  {w : PAM4D.Grid 4 → ℂ} {ε : ℝ}


open Trajectory (Chart)
open Trajectory.Chart
variable {v : Chart} {d : LocalPlan (v.rate/2)} {s : Plan d.s.β} {m : Method s.setup}
  {j : ℕ} {z : ℝ}


open Batch
variable {F : ℝ → ℝ} {x c : ℝ}

abbrev twoChart (v : Chart) : Chart := {v with L := 2, hL := by norm_num}

theorem top_interval (hh : GateWindow W φ m B J R (scale f.i.last))
    (hi : 1 ≤ f.i.length) (hj : b.M < J)
    (g : Gauge W φ m.half B f.i.length)
    (hs : ∀ t ∈ points (b.ends f.i), Trajectory.Body.Safe (d.s.β/2) J f.i.length (f.body t))
    (hcut : ∀ t ∈ points (b.ends f.i), CutSignal (g.sample (f.body t)) P
      R (-d.s.β*scale f.i.last) (F t))
    (hD : D ⊆ points (b.ends f.i)) (hu : ∀ t ∈ D, |F t| ≤ R)
    (hx : |x| ≤ 2*Real.exp (2*f.i.length)) :
    let v := twoChart v
    v.SafeMasses φ W d B s m J (4*R) (Vary.atMass f.initial x hx) f.i.last D := by
  intro v
  obtain ⟨hl,hr⟩ := f.i.dyadic hi
  refine ⟨fun t ht => box_width φ b f.i hj (hD ht),?_⟩
  intro t ht hn w
  have he := hs t (hD ht)
  have hm := first_mate (w := w) (hn := hn) g he.toInside hr.le
  have hp := hh.signal_prefix hl hr.le g he (hcut t (hD ht)) (hu t ht) hm (final_radius _).le
  exact hp

theorem top_mean (hh : GateWindow W φ m B J R (scale f.i.last))
    (hi : 1 ≤ f.i.length)
    (g : Gauge W φ m.half B f.i.length)
    (hs : Trajectory.Body.Safe (d.s.β/2) J f.i.length (f.body c))
    (hcut : CutSignal (g.sample (f.body c)) P R (-d.s.β*scale f.i.last) x)
    (hu : |x| ≤ R)
    (hn : 0 < (⌊f.i.length⌋₊:ℝ)) (hw : Nonempty (Mesh s.setup (scale f.i.last) (micro (2+1) B f.i)))
    (hk : GateLinks W φ m B f.i.length) (hf : ∀ w : Mesh s.setup (scale f.i.last) (micro (2+1) B f.i),
      ∀ c ∈ points (b.ends f.i), GateFace W φ m B (4*R) (firstSample W φ m B f hn w c))
    (hc : c ∈ points (b.ends f.i)) (hmass : |c| ≤ 2*Real.exp (2*f.i.length)) :
    let v := twoChart v
    |x - Real.exp (-d.s.β*scale f.i.last)^2 *
      v.physicalMean φ W d B s m (v.radialChoice d B s) f.i.last f.i f.G c / f.i.variance| ≤ R/24 := by
  intro v
  obtain ⟨hl,hr⟩ := f.i.dyadic hi
  rw [v.physical_terminal φ W d B s m f.i.last f.i f.cube hn hw c (f.i.y*Real.sqrt f.G.det/f.i.length-1)
    (Seed.point_mass rfl hmass)]
  let w := v.radialChoice d B s f.i.last f.i hw
  have hm := first_mate (w := w) (hn := hn) g hs.toInside hr.le
  exact hh.signal_price hl hr.le g hs hcut hu hm (final_radius _) (hf w c hc) hk

theorem top_between (hh : GateWindow W φ m B J R (scale f.i.last))
    (hi : 1 ≤ f.i.length) (hN : 1 ≤ scale f.i.last) (hj : b.M < J)
    (g : Gauge W φ m.half B f.i.length)
    (hs : ∀ t ∈ points (b.ends f.i), Trajectory.Body.Safe (d.s.β/2) J f.i.length (f.body t))
    (hcut : ∀ t ∈ points (b.ends f.i), CutSignal (g.sample (f.body t)) P
      R (-d.s.β*scale f.i.last) (F t))
    (hn : 0 < (⌊f.i.length⌋₊:ℝ)) (hw : Nonempty (Mesh s.setup (scale f.i.last) (micro (2+1) B f.i)))
    (hk : GateLinks W φ m B f.i.length) (hf : ∀ w : Mesh s.setup (scale f.i.last) (micro (2+1) B f.i),
      ∀ c ∈ points (b.ends f.i), GateFace W φ m B (4*R) (firstSample W φ m B f hn w c))
    (hmass : ∀ t ∈ points (b.ends f.i), |t| ≤ 2*Real.exp (2*f.i.length))
    (hdef : |f.i.y*Real.sqrt f.G.det/f.i.length-1| ≤ 1/Real.sqrt f.i.length)
    (hseg : (twoChart v).EndSegments φ W d B s m J (4*R) f.i.last)
    (hcube : matrixCube f.G (1/Real.sqrt f.i.length))
    (hη : 0 < v.η)
    (hF : ContinuousOn F (points (b.ends f.i)))
    (h₁ : c ∈ points (b.ends f.i)) (h₂ : x ∈ points (b.ends f.i))
    (h₃ : |F c| ≤ 7/8*R) (h₄ : |F x| ≤ 7/8*R) :
    ∀ t ∈ uIcc c x, |F t| ≤ R := by
  let v₀ := v
  let v := twoChart v
  let G := fun t => Real.exp (-d.s.β*scale f.i.last)^2 *
    v.physicalMean φ W d B s m (v.radialChoice d B s) f.i.last f.i f.G t / f.i.variance
  have hd : uIcc c x ⊆ points (b.ends f.i) := uIcc_subset_Icc h₁ h₂
  refine band_between_margin (G := G) (hF.mono hd)
    (by linarith only [hh.radius]) ?_ ?_ h₃ h₄
  · intro t ht hu
    exact top_mean (v:=v₀) hh hi g (hs t (hd ht)) (hcut t (hd ht)) hu hn hw hk hf (hd ht)
      (hmass t (hd ht))
  intro a y he ha hu
  have hy := he.trans hd
  have hm := hmass y (hy (right_mem_Icc.mpr ha))
  have ho : uIoo a y ⊆ Icc a y := by rw [uIoo_of_le ha]; exact Ioo_subset_Icc_self
  have ht := top_interval (v:=v₀) hh hi hj g hs hcut (ho.trans hy) (fun t ht => hu t (ho ht)) hm
  obtain ⟨hl,hr⟩ := f.i.dyadic hi
  have hsl := hseg f.i.last le_rfl (Vary.atMass f.initial y hm) hl hr.le a
    (hmass a (hy (left_mem_Icc.mpr ha))) (show v.ShortClock (Vary.atMass f.initial y hm) from ⟨hcube,hdef⟩) ht
  have hp := Real.rpow_le_one_of_one_le_of_nonpos hN (neg_nonpos.mpr hη.le)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hsl.falls (mul_pos s.beta (scale_pos _)) f.i.length_pos (by linarith only [hp]) ha)
    (sq_nonneg _)) f.i.variance_pos.le

end Critical.Shield.Method.Vary.MatrixStart
