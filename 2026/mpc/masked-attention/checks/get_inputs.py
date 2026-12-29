"""Download the pinned public model and corpus into the Hugging Face cache."""
from huggingface_hub import hf_hub_download, snapshot_download
if __name__ == "__main__":
    print(hf_hub_download("Salesforce/wikitext", "wikitext-2-raw-v1/test-00000-of-00001.parquet",
                          repo_type="dataset", revision="b08601e04326c79dfdd32d625aee71d232d685c3"))
    print(snapshot_download("Qwen/Qwen3.5-0.8B", revision="2fc06364715b967f1860aea9cf38778875588b17",
                            allow_patterns=["*.json","*.safetensors","merges.txt","*.jinja"]))
