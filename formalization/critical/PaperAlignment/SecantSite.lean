import PaperAlignment.SecantChained
import PaperAlignment.ReferenceRange
import Critical.StripFace

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantSiteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}


def facePoint (L : ℝ) (x : State) : Input := (-L,x,x)

theorem chord_site (hn : 2 ≤ N) (hl : N ≤ L) (hu : L ≤ 2*N)
    (hb : 2*β ≤ 1) (hx : Trajectory.Body.Safe β J L x)
    (ht : Through (v.sample x) P (-β*L) R) :
    Site W φ m B J R N L ⌊L⌋₊ (facePoint L x) := by
  obtain ⟨j,hj⟩ := v.face hx hb le_rfl (by linarith only [hn,hl])
  have hs := hx.toInside.size (by linarith only [hn,hl]) (Nat.lt_floor_add_one L).le
  have hh : -L ∈ Icc (-(⌊L⌋₊:ℝ)-1) (-(⌊L⌋₊:ℝ)) :=
    ⟨by linarith only [Nat.lt_floor_add_one L],neg_le_neg (Nat.floor_le v.pos.le)⟩
  refine ⟨⟨hh,hs,hs⟩,by simpa [facePoint] using hl,by simp [facePoint],hu,?_,?_⟩
  · simp only [facePoint,dist_self]
    positivity
  · change ∃ (s : Gauge W φ m B (- -L)) (i : ℕ), CheckAt s x J R (-β*L) i
    rw [neg_neg]
    exact ⟨v,j,hx,ht,hj⟩

theorem chord_distance (hn : 2 ≤ N) (hl : N ≤ L) (hu : L ≤ 2*N) (he : 0 < ε)
    (hd : ‖kinetic b - kinetic x‖ ≤ N^(-ε)) :
    ∀ i j, |G x i j - G b i j| ≤ 2*(⌊L⌋₊:ℝ)^(-(ε/2)) := by
  have hN : 0 < N := by linarith only [hn]
  have hL : 0 < L := hN.trans_le hl
  have hm := Nat.lt_floor_add_one L
  have hi : (0:ℝ) < ⌊L⌋₊ := by linarith only [hn,hl,hm]
  have hs : (⌊L⌋₊:ℝ) ≤ N^2 := (Nat.floor_le hL.le).trans (hu.trans (by nlinarith only [hn]))
  have h₀ : N^(-ε) ≤ (⌊L⌋₊:ℝ)^(-(ε/2)) := by
    have hh := Real.rpow_le_rpow_of_nonpos hi hs (neg_nonpos.mpr (half_pos he).le)
    rw [←Real.rpow_natCast_mul hN.le,show (↑(2:ℕ):ℝ)* -(ε/2) = -ε by push_cast;ring] at hh
    exact hh
  intro i j
  rw [abs_sub_comm,G,G,Matrix.of_apply,Matrix.of_apply,add_sub_add_left_eq_sub,
    ← Real.norm_eq_abs]
  exact (norm_le_pi_norm (kinetic b - kinetic x) (Trajectory.Body.index i j)).trans
    ((hd.trans h₀).trans (by linarith only [h₀,(norm_nonneg _).trans hd]))

def normalizedReadout (v : Gauge W φ m B L) (N : ℝ) (b x : State) : Fast :=
  Secant.normalize N (v.frozenClock N (facePoint L x) b)
    (entries (v.frozenMatrix N (facePoint L x) b))

def ReadingDomain (v : Gauge W φ m B L) (N J R ε : ℝ) (b : State) : Set State :=
  {x | Trajectory.Body.Safe β J L x ∧ Through (v.sample x) P (-β*L) R ∧
       ‖kinetic b - kinetic x‖ ≤ N^(-ε)}

end Gauge
end Critical.Shield.Method.Vary
