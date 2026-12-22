import PaperAlignment.ShapeSweepGuard

/-! Compact neighborhoods of every reachable point are enough. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep
open Trajectory
local instance sweepPortionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {L : ℝ} {hL : 0 < L}

variable {base : Frame} {x z : Place} {C e b s : ℝ} {K : Set Place}

open RealAxis Shield Shield.Method Shield.Method.Vary
variable {β N B D : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {F : ShapeGauges W φ ψ m D L}
local notation "Input" => ℝ × Body × Body
local notation "Coord" => Set.Icc (0:ℝ) 1

variable {r : ℕ} {ν : Law} {δ : ℝ} {J R H ε α : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω]
open ShapeGauges Tangent.Match

theorem interior_of_tangent {w : Place} {h : w.1 ∈ Icc (0:ℝ) 1}
    {hu : β ≤ 1/100000000} (ht : tangent F C H w h hu) :
    ∀ᶠ z : Place in 𝓝 w, z.2.Inside L := by
  obtain ⟨hw,_⟩ := ht
  have hi : Continuous (input L) := by unfold input; fun_prop
  filter_upwards [(hi.tendsto w).eventually hw] with z hz
  have hh : z.2.Inside (- -L) := hz.inside
  rwa [neg_neg] at hh

def certified (F : ShapeGauges W φ ψ m D L) (C H J R : ℝ)
    (hu : β ≤ 1/100000000) (w : Place) : Prop :=
  ∃ h : w.1 ∈ Icc (0:ℝ) 1, screened F J R w h ∧ tangent F C H w h hu

theorem full_advance (hx : x ∈ domain L)
    (hg : ((physical hL base).f x).G = 1) (hbase : base.i.length ≠ L)
    (he : 0 ≤ e)
    (hh : Paper.BL.ld ν ((physical hL base).law φ ψ W x) + (r:ℝ)*(3*e) < δ)
    (hu : β ≤ 1/100000000)
    (ht : TapeReady F) (hA : 64 ≤ L) (hP : ShapeSolve.price C H ≤ L)
    (hC : 1 ≤ C) (hα : 10*α ≤ Critical.Budget.tau Critical.Budget.a)
    (hD : 0 ≤ Seed.View.D q)
    (hr : 20*α ≤ 1) (he₁ : testCost L (Seed.View.D q) α < e)
    (he₂ : C*Real.exp (-5*α*L) ≤ e)
    (hε : Freeze.Tolerance (10*q.δ) ε) (hs : 1/Real.sqrt L ≤ ε)
    (hm : 0 ≤ ShapeSolve.price C H)
    (hM : (price (ShapeSolve.price C H)+1)/L ≤ 1/32)
    (ha : ∀ w ∈ box φ ψ W hL base (price (ShapeSolve.price C H)) x.2.clock δ ν,
      certified F C H J R hu w) :
    (physical hL base).advance φ ψ W x (price (ShapeSolve.price C H)) e r := by
  let V := box φ ψ W hL base (price (ShapeSolve.price C H)) x.2.clock δ ν
  have hL₁ : 1 ≤ L := by linarith only [hA]
  have hc : IsCompact V := compact_box hL₁
  have hk : V ⊆ domain L := fun _ h => h.1
  have hm' := hm.trans (price_ge hm)
  have ho : ∀ z, ∀ h : z ∈ V, screened F J R z (hk h).1 := fun z h => (ha z h).choose_spec.1
  have hroom (z : Place) (hz : z ∈ V) :
      (F.pinned ⟨z.1,(hk hz).1⟩).Room (input L z) :=
    (ha _ hz).choose_spec.2.choose.self_of_nhds
  obtain ⟨t⟩ := measured (base := base) (hL := hL) hc hk ho hL₁ hD hα hr he₁
    ht.large.charges hε hs
  intro l hl y hy
  have hy' := ready_box hx hg hbase hl he hm' hy hh
  have hb : ((l+1:ℕ):ℝ)/r ≤ 1 := (div_le_iff₀ (by exact_mod_cast
    ((Nat.zero_le _).trans_lt hl))).mpr (by rw [one_mul]; exact_mod_cast hl)
  refine segment_of_tests hc hk (fun z hz i j => (hz.2.1 i j).trans hM) hm he hy' hb t ?_
  intro w hw
  obtain ⟨hG,hy₀,hd⟩ := confined hx hg hl he hm' hy hh hw hk
  have htw := (ha w hw.1).choose_spec.2
  obtain ⟨v,hv,htv⟩ := htw.tests ht hA hP hC hα he₂
  exact passes_of_tests hk hb hroom (box_near (hk hw.1) (interior_of_tangent htw) hG hy₀ hd) hv htv

end Sweep
end Critical.Shape
