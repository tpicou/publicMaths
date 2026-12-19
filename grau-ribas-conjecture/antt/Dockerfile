# Linux x86-64 build environment. Compile and check under docker run's RAM cap.
FROM rust:slim-bookworm@sha256:2894403668800b13e1f4fb1bc7ef3e24698c7521f25881f689eca511ee1a961e
RUN apt-get update -qq && apt-get install -y --no-install-recommends \
    ca-certificates curl g++ git libgmp-dev pkg-config python3 unzip zstd \
    && rm -rf /var/lib/apt/lists/*
RUN curl -fsSL --retry 3 -o /tmp/lean.tar.zst \
    https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.tar.zst \
    && echo '7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d  /tmp/lean.tar.zst' | sha256sum -c - \
    && mkdir /lean && tar --zstd -xf /tmp/lean.tar.zst --strip-components=1 -C /lean \
    && rm /tmp/lean.tar.zst
ENV PATH="/lean/bin:${PATH}"
CMD ["bash", "/project/antt/check.sh"]
