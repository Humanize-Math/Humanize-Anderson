import Critical.StripChord

/-! A partition for bounds obtained by integrating the kinetic
speed along a curve. Its coordinate records cumulative allowed
travel. It uses precisely the times of the original partition. -/
noncomputable section
namespace Critical.Trajectory.Chart.Partition
open Modes Lifts
set_option maxHeartbeats 260000
variable {N K δ c x y d : ℝ} (p : Partition K N δ c)

def distanceAt (i : ℕ) : MatrixData :=
  fun _ => ∑ j ∈ Finset.range i, p.θ j * moveCost K N δ

theorem distance_step {i : ℕ} (hi : i < p.n) :
    ‖p.distanceAt (i+1)-p.distanceAt i‖ = p.θ i * moveCost K N δ := by
  have he : p.distanceAt (i+1)-p.distanceAt i = fun _ => p.θ i * moveCost K N δ := by
    funext l
    rw [Pi.sub_apply,distanceAt,distanceAt,Finset.sum_range_succ,add_sub_cancel_left]
  rw [he,pi_norm_const,Real.norm_eq_abs,abs_of_nonneg ((norm_nonneg _).trans (p.shift i hi))]

def travel : Partition K N δ c where
  n := p.n
  θ := p.θ
  length := p.length
  count := p.count
  nonneg := p.nonneg
  anchor := p.distanceAt
  speed _ hi := Secant.chord (p.distance_step hi).le
  rate := p.rate

variable {p}

theorem Track.travel_bound (h : p.Track x y d) (hh : 0 ≤ sensitivity K N δ d) :
    p.travel.Track x y d := by
  obtain ⟨z,hx,hy,hz⟩ := h
  refine ⟨z,hx,hy,?_⟩
  intro i hi
  obtain ⟨f,g,hf,hg,he,hj,hg'⟩ := hz i hi
  have hu := hg'.bound
  rw [sub_zero] at hu
  have h₀ := hu.trans (mul_le_mul_of_nonneg_left (p.shift i hi) hh)
  rw [← p.distance_step hi] at h₀
  obtain ⟨k,hk,hk',hp⟩ := Secant.chord h₀
  exact ⟨f,k,hf,hk'.trans hg,he,by rw [hk];exact hj,hp⟩

end Critical.Trajectory.Chart.Partition
