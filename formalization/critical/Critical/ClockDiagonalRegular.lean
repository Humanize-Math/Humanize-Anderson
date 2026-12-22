import Critical.ClockDiagonalSite

/-! Sitewise regularity, with the integer-boundary comparison used only for positivity. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance diagonalRegularFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 85000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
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


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))




theorem site_shot (g : Gauge W φ m B A)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (ha : N ≤ A) (hl : A ≤ 2*N) :
    g.Shot (-N/100) := by
  obtain ⟨l,h₁,h₂⟩ := g.time_face hb hβ ha hl (0:State)
  obtain ⟨h₃,h₄,_⟩ := g.scan_agree (v:=g) le_rfl rfl h₁ h₂
  exact ⟨h₃.le,h₄⟩

private theorem left_pos {T E : ℝ} (hb : 0 < B) (hβ : β ≤ 1/100000000)
    (hN : 0 < N) (he : FaceValues W φ m B J R N T) (hr : BoundaryValues W φ m B J R N E)
    (hp : 0 ≤ E) (hd : E ≤ 1/(8*N)) (g : Gauge W φ m B A) (v : Gauge W φ m B M)
    (ha : N ≤ A) (hl : A ≤ M) (hu : M ≤ (⌊A⌋₊:ℝ)+1) (hm : M ≤ L) (hh : L ≤ 2*N)
    {l : ℕ} (hv : CheckAt v x J R (-β*L) l) :
    1/(8*N) ≤ g.scanVar M x (-N/100) := by
  have hm' := ha.trans hl
  obtain ⟨j,hj,hj'⟩ := v.time_face hb hβ hm' (hm.trans hh) x
  obtain ⟨hi,hi',_⟩ := v.scan_agree (v:=v) le_rfl rfl hj hj'
  obtain ⟨_,hv',_⟩ := v.scan_first (v:=v) le_rfl rfl hj hj'
  have hb' := (he v hm' hm hh hv.valid hv.cap _ hi _ hi hi' hi').1
  rw [← hv'] at hb'
  exact lower_after_change hN hb' hd
    (hr.readings hp g v ha hl hm hh hu hv.valid hv.cap hj hj').1

private theorem interior_cube (hn : 16384 ≤ N) (hk : 128*K ≤ N)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (hs : Shift W φ m B J R N ((K/N)/2))
    (g : Gauge W φ m B A) (v : Gauge W φ m B M)
    (ha : N ≤ A) (hl : A ≤ M) (hu : M < (⌊A⌋₊:ℝ)+1) (hm : M ≤ L) (hh : L ≤ 2*N)
    {l : ℕ} (hv : CheckAt v x J R (-β*L) l) :
    matrixCube (g.scanMatrix M x (-N/100)) (1/64) := by
  have hm' := ha.trans hl
  have hf : ⌊M⌋₊ = ⌊A⌋₊ := (Nat.floor_eq_iff v.pos.le).mpr
    ⟨(Nat.floor_le g.pos.le).trans hl,hu⟩
  obtain ⟨j,hj,hj'⟩ := v.time_face hb hβ hm' (hm.trans hh) x
  obtain ⟨hi,hi',_⟩ := g.scan_agree (v:=v) hl hf hj hj'
  obtain ⟨hm'',_,_⟩ := g.scan_first (v:=v) hl hf hj hj'
  rw [hm'']
  exact scan_inner_cube hn hk hv.valid hm' (hs v hm' hm hh hv.valid hv.cap _ hi hi')

theorem diagonal_sites (h : PeelControl W φ q m 2 B J rates tail)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m) :
    ∃ X : ℝ, ∀ {r : Rules}, X ≤ r.K → ∀ R : ℝ, ∀ᶠ N in atTop,
      Gain W φ m B J R (rates.height φ β J) N r →
      BoundaryValues W φ m B J R N (Real.exp (-(4*r.c*N))) →
      ∀ {n : ℕ} {L A : ℝ} (g : Gauge W φ m B A) {w : Input},
        ⌊A⌋₊ = n → N ≤ A → A ≤ -w.1 → Site W φ m B J R N L n w →
        g.DiagonalSite N w := by
  obtain ⟨_,_,he⟩ := face_values h hb hβ d
  obtain ⟨X,hX⟩ := shift_order h hb hβ d
  obtain ⟨Y,hY⟩ := shift_derivative h hb hβ d
  refine ⟨max X Y,?_⟩
  intro r hk R
  filter_upwards [he,hX,hY (r:=r) (le_of_max_le_right hk),
    eventually_ge_atTop (16384:ℝ),eventually_ge_atTop (128*r.K),
    rooms W φ m B J R,boundary_discount r] with N he hX hY hn hk' hm hd
  intro hg hr n L A g w hn' ha hl hs
  obtain ⟨v,_,hv⟩ := hs.gauge
  have hN : 0 < N := by linarith only [hn]
  have hu : -w.1 ≤ (⌊A⌋₊:ℝ)+1 := by rw [hn']; linarith only [hs.range.1.1]
  have hp := left_pos hb hβ hN (he hg) hr (Real.exp_pos _).le hd.1 g v ha hl hu
    hs.top hs.short hv
  have hw := hm (L:=L) g hn' ha w hl hs
  have ht := site_shot g hb hβ ha (hl.trans (hs.top.trans hs.short))
  refine ⟨hw,ht,local_modes hw hl ht,lt_of_lt_of_le (by positivity) hp,hp,?_⟩
  intro ht'
  exact ⟨interior_cube hn hk' hb hβ (hX (le_of_max_le_left hk) hg) g v ha hl ht'
    hs.top hs.short hv,hY hg g hn' hl (by rwa [← hn']) hs⟩

end Gauge
end Critical.Shield.Method.Vary
